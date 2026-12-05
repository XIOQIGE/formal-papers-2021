module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15001.NullclinesAndPortraits

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Riemann Problem Wave Decomposition and Boomerang Flux Witnesses

Formalizes Proposition 1 and the motivating non-monotone
``boomerang'' flux example from Section 2 (`02-Problem-statement.tex`)
of `arXiv:2111.15001v1`, together with concrete joint non-vacuity witnesses for all standing
assumptions `(F1)`--`(F4)`, `(A1)`--`(A3)`, and capillary positivity:

1. **Riemann wave decomposition (`prop_solution_RP`, `prop_solution_RP_general_c`)**: for any
   `cR < cL` in `[0, 1]` and any shock speed `v` in the chord-tangency range
   `[1 / (1 + d₁), min (vTan cR) (vTan cL)]`, choosing `s⁻ = sUpper f d₁ cL v` and
   `s⁺ = sLower f d₁ cR v` produces a speed-compatible triple
   `(1, cL) →^s (s⁻, cL) →^{c-shock} (s⁺, cR) →^s (0, cR)`.
2. **Mobility-parametrized Buckley--Leverett fluxes (`mobilityFlux`)**: proves that any positive
   `C²` mobility `μ : [0, 1] → ℝ` that strictly increases on `(0, c^M)` and strictly decreases on
   `(c^M, 1)` satisfies `FractionalFlowAssumptions (mobilityFlux μ)`.
3. **Symmetric and asymmetric boomerang models (`boomerangFlux`, `asymBoomerangFlux`)**:
   proves that `μ(c) = 1 + 4c(1 - c)` satisfies `(F1)`--`(F4)` with `f(s, 1) = f(s, 0)` and
   exhibits Lax admissibility degeneracy (`vMax = vTan 0 = vTan 1`, portrait `typeII_IV`, and
   `s⁻ = s⁺ = sTan 0` with zero saturation jump), whereas `μ(c) = 2 + 2c - (3/2)c²` exhibits
   non-degenerate `typeII_IV` boundary behavior (`sLower 0 vMax < sUpper 1 vMax`).
4. **Concrete adsorption and capillary witnesses (`modelAdsorption`, `constOneCapillary`)**:
   proves `AdsorptionAssumptions (fun c ↦ 2c - c²/2)` and `CapillaryAssumptions (fun _ ↦ 1)`.

## Main declarations

* `Papers.arxiv_2111_15001.prop_solution_RP`, `prop_solution_RP_general_c`:
  existence of the `s`-wave / `c`-shock / `s`-wave Riemann decomposition.
* `Papers.arxiv_2111_15001.mobilityFlux`, `fractionalFlowAssumptions_mobilityFlux`:
  Buckley--Leverett flux with unimodal mobility and verification of `(F1)`--`(F4)`.
* `Papers.arxiv_2111_15001.boomerangMobility`, `boomerangFlux`,
  `fractionalFlowAssumptions_boomerangFlux`, `boomerangFlux_one_eq_zero`,
  `boomerangFlux_lax_degeneracy`, `boomerangFlux_lax_unique_cShock`:
  symmetric boomerang flux and Lax-criterion degeneracy.
* `Papers.arxiv_2111_15001.asymBoomerangMobility`, `asymBoomerangFlux`,
  `fractionalFlowAssumptions_asymBoomerangFlux`, `asymBoomerangFlux_nondegenerate_typeII_IV`:
  asymmetric boomerang flux with strict saturation jump at `vMax`.
* `Papers.arxiv_2111_15001.modelAdsorption`, `adsorptionAssumptions_modelAdsorption`,
  `constOneCapillary`, `capillaryAssumptions_constOne`, `joint_nonvacuity_witnesses`.

## Source correspondence

* `02-Problem-statement.tex` §2.2: `prop_solution_RP`,
  `prop_solution_RP_general_c`.
* `02-Problem-statement.tex` §2.3: `mobilityFlux`, `boomerangFlux`,
  `boomerangFlux_one_eq_zero`, `boomerangFlux_lax_degeneracy`.

## Formalization Notes

None in these sections.
-/

public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

/-! ### 1. Proposition 1: Three-Wave Riemann Problem Decomposition -/

section RiemannDecomposition

/-- **Proposition 1 — general boundary concentrations**: for any
`0 ≤ cR < cL ≤ 1` and any speed `v ∈ [1 / (1 + d₁), min (vTan cR) (vTan cL)]` with chord slope
`d₁ = (a(cL) - a(cR)) / (cL - cR)`, choosing `s⁻ = sUpper f d₁ cL v` and `s⁺ = sLower f d₁ cR v`
produces a speed-compatible three-wave decomposition
`(1, cL) →^s (s⁻, cL) →^{c-shock} (s⁺, cR) →^s (0, cR)`. -/
theorem prop_solution_RP_general_c {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {cR cL v : ℝ}
    (hcR0 : 0 ≤ cR) (hcRL : cR < cL) (hcL1 : cL ≤ 1)
    (hv : v ∈ Icc (1 / (1 + adsorptionChordSlope a cL cR))
      (min (vTan f (adsorptionChordSlope a cL cR) cR)
        (vTan f (adsorptionChordSlope a cL cR) cL))) :
    let d₁ := adsorptionChordSlope a cL cR
    let sMinus := sUpper f d₁ cL v
    let sPlus := sLower f d₁ cR v
    IsSWave (1, cL) (sMinus, cL) ∧
      IsCShock f a (sMinus, cL) (sPlus, cR) v ∧
      IsSWave (sPlus, cR) (0, cR) ∧
      sWaveRightStateSpeed f cL sMinus 1 ≤ v ∧
      v ≤ sWaveLeftStateSpeed f cR 0 sPlus := by
  dsimp only
  set d₁ := adsorptionChordSlope a cL cR
  set sMinus := sUpper f d₁ cL v
  set sPlus := sLower f d₁ cR v
  have hd1 : 0 < d₁ := (adsorption_chord_inequalities ha hcR0 hcRL hcL1).1
  have hcR : cR ∈ Icc (0 : ℝ) 1 := ⟨hcR0, hcRL.le.trans hcL1⟩
  have hcL : cL ∈ Icc (0 : ℝ) 1 := ⟨hcR0.trans hcRL.le, hcL1⟩
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv.1
  have hU := sUpper_spec hf hd1 hcL hv.1 (hv.2.trans (min_le_right _ _))
  have hL := sLower_spec hf hd1 hcR hv0 (hv.2.trans (min_le_left _ _))
  have hstL := (raySlope_unimodal hf hd1 hcL).1
  have hstR := (raySlope_unimodal hf hd1 hcR).1
  have hsM : sMinus ∈ Icc (0 : ℝ) 1 := ⟨hstL.1.le.trans hU.1.1, hU.1.2⟩
  have hsP : sPlus ∈ Icc (0 : ℝ) 1 := ⟨hL.1.1.le, hL.1.2.trans hstR.2.le⟩
  have hspL : sWaveRightStateSpeed f cL sMinus 1 ≤ v := by
    rcases eq_or_lt_of_le hsM.2 with hsM1 | hsM_lt
    · have h11 : sWaveRightStateSpeed f cL 1 1 = partialS f 1 cL :=
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl _)
      rw [hsM1, h11, (hf.2.2.2.1 cL hcL).2]
      exact hv0.le
    · refine (sWaveRightStateSpeed_bounds hf hcL hsM.1 hsM_lt le_rfl).2 v fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · simp
      · linarith [hU.2.2.2.1 s ⟨hgt, hs.2⟩, hU.2.1]
  have hspR : v ≤ sWaveLeftStateSpeed f cR 0 sPlus :=
    (sWaveLeftStateSpeed_bounds hf hcR le_rfl hL.1.1 hsP.2).2 v fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · simp
      · linarith [hL.2.2.2.1 s ⟨hs.1, hlt⟩, hL.2.1]
  exact ⟨⟨rfl, hcL, hsM.1, hsM.2, le_rfl⟩,
    ⟨⟨⟨hsM, hcL⟩, ⟨hsP, hcR⟩,
      (rankineHugoniot_iff_of_c_ne f a hcRL.ne' v).mpr ⟨hU.2.1, hL.2.1⟩⟩, hcRL.ne'⟩,
    ⟨rfl, hcR, le_rfl, hsP.1, hsP.2⟩, hspL, hspR⟩

/-- **Proposition 1**: under `(F1)`--`(F4)` and `(A1)`--`(A3)`,
there exist `s⁻, s⁺ ∈ [0, 1]` and `v > 0` such that
`(1, 1) →^s (s⁻, 1) →^{c-shock} (s⁺, 0) →^s (0, 0)` is a speed-compatible Riemann wave triple. -/
theorem prop_solution_RP {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) :
    ∃ sMinus sPlus v : ℝ,
      0 < v ∧
      IsSWave (1, 1) (sMinus, 1) ∧
      IsCShock f a (sMinus, 1) (sPlus, 0) v ∧
      IsSWave (sPlus, 0) (0, 0) ∧
      IsRiemannTripleCompatible f a sMinus sPlus v := by
  set d₁ := adsorptionChordSlope a 1 0
  have hd1 : 0 < d₁ :=
    (adsorption_chord_inequalities ha (cPlus := 0) (cMinus := 1) le_rfl zero_lt_one le_rfl).1
  obtain ⟨hcStar_Ioo, _, hvMin_gt1, _, hcStar_rest⟩ := vMin_and_cStar_spec hf hd1
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hvMin_le_vTan0 : vMin f d₁ ≤ vTan f d₁ 0 :=
    (hcStar_rest 0 hc0 hcStar_Ioo.1.ne).1.le
  have hvMin_le_vTan1 : vMin f d₁ ≤ vTan f d₁ 1 :=
    (hcStar_rest 1 hc1 hcStar_Ioo.2.ne').1.le
  set v := vMin f d₁
  have hv_mem : v ∈ Icc (1 / (1 + d₁)) (min (vTan f d₁ 0) (vTan f d₁ 1)) :=
    ⟨hvMin_gt1.le, le_min hvMin_le_vTan0 hvMin_le_vTan1⟩
  obtain ⟨hw1, hcshock, hw2, hsp1, hsp2⟩ :=
    prop_solution_RP_general_c hf ha le_rfl zero_lt_one le_rfl hv_mem
  refine ⟨sUpper f d₁ 1 v, sLower f d₁ 0 v, v,
    lt_trans (by positivity) hvMin_gt1, hw1, hcshock, hw2, ?_⟩
  exact ⟨⟨hw1.2.2.1, hw1.2.2.2.1⟩, ⟨hw2.2.2.2.1, hw2.2.2.2.2⟩, hcshock, hsp1, hsp2⟩

end RiemannDecomposition

/-! ### 2. Mobility-Parametrized Buckley--Leverett Fluxes -/

section MobilityFlux

/-- Buckley--Leverett fractional flow `f(s, c) = s² / (s² + μ(c)(1 - s)²)` parametrized by the
water-to-polymer viscosity ratio `μ(c) > 0`. -/
def mobilityFlux (μ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 / (p.1 ^ 2 + μ p.2 * (1 - p.1) ^ 2)

theorem mobilityFlux_def (μ : ℝ → ℝ) :
    mobilityFlux μ = fun p : ℝ × ℝ ↦ p.1 ^ 2 / (p.1 ^ 2 + μ p.2 * (1 - p.1) ^ 2) := by rfl

@[simp]
theorem mobilityFlux_apply (μ : ℝ → ℝ) (p : ℝ × ℝ) :
    mobilityFlux μ p = p.1 ^ 2 / (p.1 ^ 2 + μ p.2 * (1 - p.1) ^ 2) := by rfl

private lemma hasDerivAt_sq (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
  refine ((hasDerivAt_id s).mul (hasDerivAt_id s)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact Filter.Eventually.of_forall fun x ↦ sq x
  · simp only [id_eq]; ring

private lemma mobilityFlux_denom_pos {μ : ℝ → ℝ} (hμPos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < μ c)
    (s : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < s ^ 2 + μ c * (1 - s) ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa using hμPos c hc
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs0)
      (mul_nonneg (hμPos c hc).le (sq_nonneg _))

private lemma hasDerivAt_one_sub (s : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
  ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_sq (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - s)) s :=
  ((hasDerivAt_one_sub s).pow 2).congr_deriv (by ring)

private lemma hasDerivAt_mobilityFlux_s {μ : ℝ → ℝ} (hμPos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < μ c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ mobilityFlux μ (x, c))
      (2 * μ c * s * (1 - s) / (s ^ 2 + μ c * (1 - s) ^ 2) ^ 2) s := by
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 + μ c * (1 - x) ^ 2)
      (2 * s + μ c * (-2 * (1 - s))) s :=
    (hasDerivAt_sq s).add ((hasDerivAt_one_sub_sq s).const_mul (μ c))
  have hden_ne : s ^ 2 + μ c * (1 - s) ^ 2 ≠ 0 := (mobilityFlux_denom_pos hμPos s hc).ne'
  refine ((hasDerivAt_sq s).div hden hden_ne).congr_deriv ?_
  field_simp [hden_ne]; ring

private lemma partialS_mobilityFlux_eq {μ : ℝ → ℝ} (hμPos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < μ c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    partialS (mobilityFlux μ) s c =
      2 * μ c * s * (1 - s) / (s ^ 2 + μ c * (1 - s) ^ 2) ^ 2 := by
  rw [partialS_apply]
  exact ((hasDerivAt_mobilityFlux_s hμPos hc s).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

private lemma partialSS_mobilityFlux_eq {μ : ℝ → ℝ} (hμPos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < μ c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    partialSS (mobilityFlux μ) s c =
      2 * μ c * (μ c * (1 - s) ^ 2 * (1 + 2 * s) - s ^ 2 * (3 - 2 * s)) /
        (s ^ 2 + μ c * (1 - s) ^ 2) ^ 3 := by
  let g : ℝ → ℝ := fun x ↦ 2 * μ c * x * (1 - x) / (x ^ 2 + μ c * (1 - x) ^ 2) ^ 2
  have hcongr : EqOn (fun x ↦ partialS (mobilityFlux μ) x c) g (Icc 0 1) :=
    fun x hx ↦ partialS_mobilityFlux_eq hμPos hc hx
  rw [partialSS_apply, derivWithin_congr hcongr (hcongr (Ioo_subset_Icc_self hs)),
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * μ c * x) (2 * μ c) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * μ c)
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * μ c * x * (1 - x)) (2 * μ c * (1 - 2 * s)) s :=
    (h1.mul (hasDerivAt_one_sub s)).congr_deriv (by ring)
  have hD : HasDerivAt (fun x : ℝ ↦ x ^ 2 + μ c * (1 - x) ^ 2)
      (2 * s + μ c * (-2 * (1 - s))) s :=
    (hasDerivAt_sq s).add ((hasDerivAt_one_sub_sq s).const_mul (μ c))
  have hD2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + μ c * (1 - x) ^ 2) ^ 2)
      (2 * (s ^ 2 + μ c * (1 - s) ^ 2) ^ 1 * (2 * s + μ c * (-2 * (1 - s)))) s := hD.pow 2
  have hD_ne : s ^ 2 + μ c * (1 - s) ^ 2 ≠ 0 := (mobilityFlux_denom_pos hμPos s hc).ne'
  dsimp only [g]
  refine (hnum.div hD2 (pow_ne_zero 2 hD_ne)).deriv.trans ?_
  field_simp [hD_ne]; ring

private lemma mobilityFlux_inflection_exists {μ_c : ℝ} (hμc : 0 < μ_c) :
    ∃! sI ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 sI,
        0 < 2 * μ_c * (μ_c * (1 - s) ^ 2 * (1 + 2 * s) - s ^ 2 * (3 - 2 * s)) /
          (s ^ 2 + μ_c * (1 - s) ^ 2) ^ 3) ∧
      (∀ s ∈ Ioo sI 1,
        2 * μ_c * (μ_c * (1 - s) ^ 2 * (1 + 2 * s) - s ^ 2 * (3 - 2 * s)) /
          (s ^ 2 + μ_c * (1 - s) ^ 2) ^ 3 < 0) := by
  let P : ℝ → ℝ := fun s ↦ μ_c * (1 - s) ^ 2 * (1 + 2 * s) - s ^ 2 * (3 - 2 * s)
  have hP_cont : Continuous P := by fun_prop
  have hP_deriv : ∀ s : ℝ, HasDerivAt P (-6 * (μ_c + 1) * s * (1 - s)) s := fun s ↦ by
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_add (1 : ℝ)
    have h5 : HasDerivAt (fun x : ℝ ↦ 3 - 2 * x) (-2) s :=
      ((hasDerivAt_const s (3 : ℝ)).sub ((hasDerivAt_id s).const_mul (2 : ℝ))).congr_deriv (by ring)
    exact ((((hasDerivAt_one_sub_sq s).const_mul μ_c).mul h3).sub
      ((hasDerivAt_sq s).mul h5)).congr_deriv (by ring)
  have hP_anti : StrictAntiOn P (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) hP_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hP_deriv s).deriv]
      have hpos : 0 < 6 * (μ_c + 1) * s * (1 - s) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hs.1) (sub_pos.mpr hs.2)
      linarith
  have hP0 : P 0 = μ_c := by simp [P]
  have hP1 : P 1 = -1 := by norm_num [P]
  have hmem0 : (0 : ℝ) ∈ Icc (P 1) (P 0) := ⟨by linarith [hP1], by linarith [hP0]⟩
  obtain ⟨sI, hsI_Icc, hsI_zero⟩ := intermediate_value_Icc' zero_le_one hP_cont.continuousOn hmem0
  have hsI_pos : 0 < sI := lt_of_le_of_ne hsI_Icc.1 fun h ↦ by rw [← h, hP0] at hsI_zero; linarith
  have hsI_lt1 : sI < 1 := lt_of_le_of_ne hsI_Icc.2 fun h ↦ by rw [h, hP1] at hsI_zero; linarith
  have hsI_mem : sI ∈ Ioo (0 : ℝ) 1 := ⟨hsI_pos, hsI_lt1⟩
  have hdenom : ∀ s : ℝ, 0 < (s ^ 2 + μ_c * (1 - s) ^ 2) ^ 3 := fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact pow_pos (by simpa using hμc) 3
    · exact pow_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs0)
        (mul_nonneg hμc.le (sq_nonneg _))) 3
  refine ⟨sI, ⟨hsI_mem, fun s hs ↦ ?_, fun s hs ↦ ?_⟩, fun s' ⟨hs'_mem, hpos', hneg'⟩ ↦ ?_⟩
  · have hPs : 0 < P s := hsI_zero ▸ hP_anti ⟨hs.1.le, hs.2.le.trans hsI_lt1.le⟩ hsI_Icc hs.2
    exact div_pos (mul_pos (mul_pos zero_lt_two hμc) hPs) (hdenom s)
  · have hPs : P s < 0 := hsI_zero ▸ hP_anti hsI_Icc ⟨hsI_pos.le.trans hs.1.le, hs.2.le⟩ hs.1
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos zero_lt_two hμc) hPs) (hdenom s)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (s' + sI) / 2 ∈ Ioo s' sI := ⟨by linarith, by linarith⟩
      have hPs : 0 < P ((s' + sI) / 2) :=
        hsI_zero ▸ hP_anti ⟨by linarith [hs'_mem.1], by linarith⟩ hsI_Icc hm.2
      exact (hneg' _ ⟨hm.1, hm.2.trans hsI_lt1⟩).not_gt
        (div_pos (mul_pos (mul_pos zero_lt_two hμc) hPs) (hdenom _))
    · have hm : (sI + s') / 2 ∈ Ioo sI s' := ⟨by linarith, by linarith⟩
      have hPs : P ((sI + s') / 2) < 0 :=
        hsI_zero ▸ hP_anti hsI_Icc ⟨by linarith, by linarith [hs'_mem.2]⟩ hm.1
      exact (hpos' _ ⟨hsI_pos.trans hm.1, hm.2⟩).not_gt
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos zero_lt_two hμc) hPs) (hdenom _))

private lemma partialC_mobilityFlux_eq {μ : ℝ → ℝ} (hμC2 : ContDiffOn ℝ 2 μ (Icc 0 1))
    (hμPos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < μ c) (s : ℝ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    partialC (mobilityFlux μ) s c =
      -(s ^ 2 * (1 - s) ^ 2 * deriv μ c) / (s ^ 2 + μ c * (1 - s) ^ 2) ^ 2 := by
  have hμ_diff : HasDerivAt μ (deriv μ c) c :=
    (((hμC2.differentiableOn (by decide) c (Ioo_subset_Icc_self hc)).differentiableAt
      (Icc_mem_nhds hc.1 hc.2))).hasDerivAt
  have hden : HasDerivAt (fun y : ℝ ↦ s ^ 2 + μ y * (1 - s) ^ 2) (deriv μ c * (1 - s) ^ 2) c := by
    simpa using (hμ_diff.mul_const ((1 - s) ^ 2)).const_add (s ^ 2)
  have hden_ne : s ^ 2 + μ c * (1 - s) ^ 2 ≠ 0 :=
    (mobilityFlux_denom_pos hμPos s (Ioo_subset_Icc_self hc)).ne'
  have hquot : HasDerivAt (fun y : ℝ ↦ mobilityFlux μ (s, y))
      (-(s ^ 2 * (1 - s) ^ 2 * deriv μ c) / (s ^ 2 + μ c * (1 - s) ^ 2) ^ 2) c := by
    refine ((hasDerivAt_const c (s ^ 2)).div hden hden_ne).congr_deriv ?_
    field_simp [hden_ne]; ring
  rw [partialC_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
  exact hquot.deriv

/-- Any positive `C²` viscosity-ratio profile `μ : [0, 1] → ℝ` that strictly increases on `(0, c^M)`
and strictly decreases on `(c^M, 1)` produces a Buckley--Leverett fractional flow `mobilityFlux μ`
satisfying all standing hypotheses `(F1)`--`(F4)`. -/
theorem fractionalFlowAssumptions_mobilityFlux {μ : ℝ → ℝ}
    (hμC2 : ContDiffOn ℝ 2 μ (Icc (0 : ℝ) 1)) (hμPos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < μ c)
    (hμUnimodal : ∃ cM ∈ Ioo (0 : ℝ) 1,
      (∀ c ∈ Ioo 0 cM, 0 < deriv μ c) ∧ (∀ c ∈ Ioo cM 1, deriv μ c < 0)) :
    FractionalFlowAssumptions (mobilityFlux μ) := by
  rw [fractionalFlowAssumptions_iff]
  have hfst : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    contDiff_fst.contDiffOn
  have hμsnd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ μ p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hμC2.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hcont2 : ContDiffOn ℝ 2 (mobilityFlux μ) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hfst.pow 2).div ((hfst.pow 2).add (hμsnd.mul ((contDiffOn_const.sub hfst).pow 2)))
      fun p hp ↦ (mobilityFlux_denom_pos hμPos p.1 hp.2).ne'
  obtain ⟨cM, hcM, hμ_pos_der, hμ_neg_der⟩ := hμUnimodal
  refine ⟨hcont2, fun c _ ↦ ⟨by simp, by simp⟩, fun s hs c hc ↦ ?_, fun c hc ↦ ?_,
    fun c hc ↦ ?_, fun s hs ↦ ⟨cM, hcM, fun c hc ↦ ?_, fun c hc ↦ ?_⟩⟩
  · rw [partialS_mobilityFlux_eq hμPos hc (Ioo_subset_Icc_self hs)]
    exact div_pos (mul_pos (mul_pos (mul_pos zero_lt_two (hμPos c hc)) hs.1) (sub_pos.mpr hs.2))
      (sq_pos_of_pos (mobilityFlux_denom_pos hμPos s hc))
  · exact ⟨by rw [partialS_mobilityFlux_eq hμPos hc (left_mem_Icc.mpr zero_le_one)]; simp,
      by rw [partialS_mobilityFlux_eq hμPos hc (right_mem_Icc.mpr zero_le_one)]; simp⟩
  · obtain ⟨sI, ⟨hsI_mem, hpos, hneg⟩, huniq⟩ := mobilityFlux_inflection_exists (hμPos c hc)
    refine ⟨sI, ⟨hsI_mem, fun s hs ↦ ?_, fun s hs ↦ ?_⟩, fun s' ⟨hs'_mem, hpos', hneg'⟩ ↦ ?_⟩
    · rw [partialSS_mobilityFlux_eq hμPos hc ⟨hs.1, hs.2.trans hsI_mem.2⟩]; exact hpos s hs
    · rw [partialSS_mobilityFlux_eq hμPos hc ⟨hsI_mem.1.trans hs.1, hs.2⟩]; exact hneg s hs
    · exact huniq s' ⟨hs'_mem,
        fun s hs ↦ (partialSS_mobilityFlux_eq hμPos hc ⟨hs.1, hs.2.trans hs'_mem.2⟩) ▸ hpos' s hs,
        fun s hs ↦ (partialSS_mobilityFlux_eq hμPos hc ⟨hs'_mem.1.trans hs.1, hs.2⟩) ▸ hneg' s hs⟩
  · have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc.1, hc.2.trans hcM.2⟩
    rw [partialC_mobilityFlux_eq hμC2 hμPos s hc_Ioo]
    have hnum := mul_pos (mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (sub_pos.mpr hs.2)))
      (hμ_pos_der c hc)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum)
      (sq_pos_of_pos (mobilityFlux_denom_pos hμPos s (Ioo_subset_Icc_self hc_Ioo)))
  · have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hcM.1.trans hc.1, hc.2⟩
    rw [partialC_mobilityFlux_eq hμC2 hμPos s hc_Ioo]
    have hnum : 0 < -(s ^ 2 * (1 - s) ^ 2 * deriv μ c) := by
      rw [show -(s ^ 2 * (1 - s) ^ 2 * deriv μ c) = s ^ 2 * (1 - s) ^ 2 * (-deriv μ c) by ring]
      exact mul_pos (mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (sub_pos.mpr hs.2)))
        (neg_pos.mpr (hμ_neg_der c hc))
    exact div_pos hnum (sq_pos_of_pos (mobilityFlux_denom_pos hμPos s (Ioo_subset_Icc_self hc_Ioo)))

end MobilityFlux

/-! ### 3. Motivating Symmetric and Asymmetric Boomerang Models -/

section BoomerangModels

/-- Symmetric boomerang mobility ratio `μ(c) = 1 + 4c(1 - c)`. -/
def boomerangMobility (c : ℝ) : ℝ := 1 + 4 * c * (1 - c)

theorem boomerangMobility_def : boomerangMobility = fun c : ℝ ↦ 1 + 4 * c * (1 - c) := by rfl

@[simp]
theorem boomerangMobility_apply (c : ℝ) : boomerangMobility c = 1 + 4 * c * (1 - c) := by rfl

/-- Symmetric boomerang fractional flow `f(s, c) = s² / (s² + (1 + 4c(1 - c))(1 - s)²)`. -/
def boomerangFlux (p : ℝ × ℝ) : ℝ := mobilityFlux boomerangMobility p

theorem boomerangFlux_def : boomerangFlux = mobilityFlux boomerangMobility := by rfl

@[simp]
theorem boomerangFlux_apply (p : ℝ × ℝ) :
    boomerangFlux p = mobilityFlux boomerangMobility p := by rfl

/-- Symmetry `f(s, 1) = f(s, 0)` of the boomerang fractional flow. -/
theorem boomerangFlux_one_eq_zero (s : ℝ) : boomerangFlux (s, 1) = boomerangFlux (s, 0) := by
  simp [boomerangFlux_apply, mobilityFlux_apply, boomerangMobility_apply]

/-- The symmetric boomerang flux satisfies all standing assumptions `(F1)`--`(F4)`. -/
theorem fractionalFlowAssumptions_boomerangFlux :
    FractionalFlowAssumptions boomerangFlux := by
  have hd : ∀ c : ℝ, HasDerivAt boomerangMobility (4 * (1 - 2 * c)) c := fun c ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 c := by
      simpa using (hasDerivAt_id c).const_mul (4 : ℝ)
    exact ((h1.mul (hasDerivAt_one_sub c)).const_add (1 : ℝ)).congr_deriv (by ring)
  refine fractionalFlowAssumptions_mobilityFlux ?_ (fun c hc ↦ ?_)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hpoly : ContDiff ℝ 2 boomerangMobility := by unfold boomerangMobility; fun_prop
    exact hpoly.contDiffOn
  · simp only [boomerangMobility_apply]; nlinarith [hc.1, hc.2]
  · rw [(hd c).deriv]; linarith [hc.2]
  · rw [(hd c).deriv]; linarith [hc.1]

private lemma boomerangFlux_sTan_one_eq_zero {d₁ : ℝ} (hd1 : 0 < d₁) :
    sTan boomerangFlux d₁ 1 = sTan boomerangFlux d₁ 0 := by
  have hf := fractionalFlowAssumptions_boomerangFlux
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hvTan_eq : vTan boomerangFlux d₁ 1 = vTan boomerangFlux d₁ 0 := by
    simp only [vTan_def, raySlope_apply, boomerangFlux_one_eq_zero]
  by_contra hne
  have hlt := raySlope_lt_vTan_of_ne hf hd1 hc0
    (Ioo_subset_Icc_self (raySlope_unimodal hf hd1 hc1).1) hne
  have hreq : raySlope boomerangFlux d₁ (sTan boomerangFlux d₁ 1) 0 = vTan boomerangFlux d₁ 0 := by
    rw [← hvTan_eq, (raySlope_unimodal hf hd1 hc1).2.2.2.2.2.2,
      raySlope_apply, raySlope_apply, boomerangFlux_one_eq_zero]
  linarith

private lemma classifyPortrait_eq_typeII_IV_of_vMax_eq {f : ℝ × ℝ → ℝ}
    (hf : FractionalFlowAssumptions f) {d₁ : ℝ} (hd1 : 0 < d₁)
    (hvMax_eq : vMax f d₁ 0 1 = min (vTan f d₁ 0) (vTan f d₁ 1)) :
    classifyPortrait f d₁ 0 1 (vMax f d₁ 0 1) = .typeII_IV := by
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨hcStar_Ioo, _, hvMin_gt1, _, _⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hvMin_lt_vMax, _⟩ := vMax_spec hf hd1 hc0 hc1 hcStar_Ioo.1 hcStar_Ioo.2
  have hvMax_pos : 0 < vMax f d₁ 0 1 :=
    lt_trans (by positivity) (hvMin_gt1.trans hvMin_lt_vMax)
  have hspec := classifyPortrait_spec hf hd1 hc0 hc1 hcStar_Ioo.1 hcStar_Ioo.2 hvMax_pos
  generalize classifyPortrait f d₁ 0 1 (vMax f d₁ 0 1) = pt at hspec ⊢
  cases pt <;>
    first
    | rfl
    | linarith [hspec.1, hvMin_gt1, hvMin_lt_vMax, hvMax_eq]
    | linarith [hspec.2.1, hvMin_gt1, hvMin_lt_vMax, hvMax_eq]

/-- **Motivating-example Lax degeneracy**: for any `d₁ > 0`, the
symmetric boomerang flux satisfies `vTan 1 = vTan 0`, `vMax = vTan 0`, portrait class `typeII_IV`
at `v = vMax`, and `sLower 0 vMax = sTan 0 = sUpper 1 vMax` (zero saturation jump). -/
theorem boomerangFlux_lax_degeneracy {d₁ : ℝ} (hd1 : 0 < d₁) :
    vTan boomerangFlux d₁ 1 = vTan boomerangFlux d₁ 0 ∧
      vMax boomerangFlux d₁ 0 1 = vTan boomerangFlux d₁ 0 ∧
      classifyPortrait boomerangFlux d₁ 0 1 (vMax boomerangFlux d₁ 0 1) = .typeII_IV ∧
      sLower boomerangFlux d₁ 0 (vMax boomerangFlux d₁ 0 1) = sTan boomerangFlux d₁ 0 ∧
      sUpper boomerangFlux d₁ 1 (vMax boomerangFlux d₁ 0 1) = sTan boomerangFlux d₁ 0 ∧
      sLower boomerangFlux d₁ 0 (vMax boomerangFlux d₁ 0 1) =
        sUpper boomerangFlux d₁ 1 (vMax boomerangFlux d₁ 0 1) := by
  have hf := fractionalFlowAssumptions_boomerangFlux
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hvTan_eq : vTan boomerangFlux d₁ 1 = vTan boomerangFlux d₁ 0 := by
    simp only [vTan_def, raySlope_apply, boomerangFlux_one_eq_zero]
  have hsTan_eq := boomerangFlux_sTan_one_eq_zero hd1
  have hv0_gt1 := one_div_one_add_lt_vTan hf hd1 hc0
  have hv0_pos : 0 < vTan boomerangFlux d₁ 0 := lt_trans (by positivity) hv0_gt1
  have hsL_eq : sLower boomerangFlux d₁ 0 (vTan boomerangFlux d₁ 0) = sTan boomerangFlux d₁ 0 :=
    (sLower_spec hf hd1 hc0 hv0_pos le_rfl).2.2.2.2.2 rfl
  have hsU_eq : sUpper boomerangFlux d₁ 1 (vTan boomerangFlux d₁ 0) = sTan boomerangFlux d₁ 0 :=
    ((sUpper_spec hf hd1 hc1 hv0_gt1.le hvTan_eq.ge).2.2.2.2.2.2 hvTan_eq.symm).trans hsTan_eq
  obtain ⟨hcStar_Ioo, _, _, _, _⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hvMin_lt_vMax, hvMax_le_vEnd, _⟩ :=
    vMax_spec hf hd1 hc0 hc1 hcStar_Ioo.1 hcStar_Ioo.2
  have hvEnd_eq : min (vTan boomerangFlux d₁ 0) (vTan boomerangFlux d₁ 1) =
      vTan boomerangFlux d₁ 0 := by rw [hvTan_eq, min_self]
  have hvMax_eq : vMax boomerangFlux d₁ 0 1 = vTan boomerangFlux d₁ 0 := by
    refine le_antisymm (hvEnd_eq ▸ hvMax_le_vEnd) ?_
    rw [vMax_def]
    refine le_csSup ⟨_, fun _ ⟨hv, _⟩ ↦ hv.2⟩
      ⟨⟨(hvMin_lt_vMax.trans_le (hvEnd_eq ▸ hvMax_le_vEnd)).le, hvEnd_eq.ge⟩, ?_⟩
    rw [hsL_eq, hsU_eq]
  exact ⟨hvTan_eq, hvMax_eq,
    classifyPortrait_eq_typeII_IV_of_vMax_eq hf hd1 (hvMax_eq.trans hvEnd_eq.symm),
    hvMax_eq ▸ hsL_eq, hvMax_eq ▸ hsU_eq, by rw [hvMax_eq, hsL_eq, hsU_eq]⟩

/-- At the Lax velocity `v = vMax boomerangFlux d₁ 0 1`, any speed-compatible Riemann triple has
`s⁻ = s⁺ = sTan boomerangFlux d₁ 0` (the constant-saturation scalar Buckley--Leverett profile). -/
theorem boomerangFlux_lax_unique_cShock {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {sMinus sPlus : ℝ} :
    let d₁ := adsorptionChordSlope a 1 0
    IsRiemannTripleCompatible boomerangFlux a sMinus sPlus (vMax boomerangFlux d₁ 0 1) →
      sMinus = sTan boomerangFlux d₁ 0 ∧ sPlus = sTan boomerangFlux d₁ 0 := by
  dsimp only
  set d₁ := adsorptionChordSlope a 1 0
  intro hcomp
  have hd1 : 0 < d₁ :=
    (adsorption_chord_inequalities ha (cPlus := 0) (cMinus := 1) le_rfl zero_lt_one le_rfl).1
  have hf := fractionalFlowAssumptions_boomerangFlux
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨hvTan_eq, hvMax_eq, _⟩ := boomerangFlux_lax_degeneracy hd1
  have hv0_pos : 0 < vMax boomerangFlux d₁ 0 1 :=
    hvMax_eq ▸ lt_trans (by positivity) (one_div_one_add_lt_vTan hf hd1 hc0)
  obtain ⟨hRH1, hRH0⟩ := (rankineHugoniot_iff_of_c_ne boomerangFlux a one_ne_zero _).mp
    hcomp.2.2.1.1.2.2
  refine ⟨?_, ?_⟩
  · rcases nullcline_slice_dichotomy hf hd1 hc1 hv0_pos hcomp.1 hRH1 with
      ⟨_, hsM⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
    · exact hsM.trans (boomerangFlux_sTan_one_eq_zero hd1)
    · linarith [hvMax_eq, hvTan_eq]
    · linarith [hvMax_eq, one_div_one_add_lt_vTan hf hd1 hc0]
  · rcases nullcline_slice_dichotomy hf hd1 hc0 hv0_pos hcomp.2.1 hRH0 with
      ⟨_, hsP⟩ | ⟨_, hlt, _⟩ | ⟨hlt, _⟩
    · exact hsP
    · linarith [hvMax_eq]
    · linarith [hvMax_eq, one_div_one_add_lt_vTan hf hd1 hc0]

/-- Asymmetric boomerang mobility ratio `μ(c) = 2 + 2c - (3/2)c²` with `μ(0) = 2 < 5/2 = μ(1)`. -/
def asymBoomerangMobility (c : ℝ) : ℝ := 2 + 2 * c - 3 / 2 * c ^ 2

theorem asymBoomerangMobility_def :
    asymBoomerangMobility = fun c : ℝ ↦ 2 + 2 * c - 3 / 2 * c ^ 2 := by rfl

@[simp]
theorem asymBoomerangMobility_apply (c : ℝ) :
    asymBoomerangMobility c = 2 + 2 * c - 3 / 2 * c ^ 2 := by rfl

/-- Asymmetric boomerang fractional flow `f(s, c) = s² / (s² + (2 + 2c - (3/2)c²)(1 - s)²)`. -/
def asymBoomerangFlux (p : ℝ × ℝ) : ℝ := mobilityFlux asymBoomerangMobility p

theorem asymBoomerangFlux_def : asymBoomerangFlux = mobilityFlux asymBoomerangMobility := by rfl

@[simp]
theorem asymBoomerangFlux_apply (p : ℝ × ℝ) :
    asymBoomerangFlux p = mobilityFlux asymBoomerangMobility p := by rfl

/-- The asymmetric boomerang flux satisfies all standing assumptions `(F1)`--`(F4)`. -/
theorem fractionalFlowAssumptions_asymBoomerangFlux :
    FractionalFlowAssumptions asymBoomerangFlux := by
  have hd : ∀ c : ℝ, HasDerivAt asymBoomerangMobility (2 - 3 * c) c := fun c ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 + 2 * x) 2 c := by
      simpa using ((hasDerivAt_id c).const_mul (2 : ℝ)).const_add (2 : ℝ)
    exact h1.sub (((hasDerivAt_sq c).const_mul (3 / 2 : ℝ)).congr_deriv (by ring))
  refine fractionalFlowAssumptions_mobilityFlux ?_ (fun c hc ↦ ?_)
    ⟨2 / 3, ⟨by norm_num, by norm_num⟩, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hpoly : ContDiff ℝ 2 asymBoomerangMobility := by unfold asymBoomerangMobility; fun_prop
    exact hpoly.contDiffOn
  · simp only [asymBoomerangMobility_apply]; nlinarith [hc.1, hc.2]
  · rw [(hd c).deriv]; linarith [hc.2]
  · rw [(hd c).deriv]; linarith [hc.1]

/-- **Non-degenerate Type II-IV witness**: for any `d₁ > 0`, the asymmetric boomerang flux
satisfies `vMax = min (vTan 0) (vTan 1) = vTan 1`, portrait class `typeII_IV` at `v = vMax`, and
strict saturation separation `sLower 0 vMax < sUpper 1 vMax`. -/
theorem asymBoomerangFlux_nondegenerate_typeII_IV {d₁ : ℝ} (hd1 : 0 < d₁) :
    vMax asymBoomerangFlux d₁ 0 1 =
        min (vTan asymBoomerangFlux d₁ 0) (vTan asymBoomerangFlux d₁ 1) ∧
      classifyPortrait asymBoomerangFlux d₁ 0 1 (vMax asymBoomerangFlux d₁ 0 1) = .typeII_IV ∧
      sLower asymBoomerangFlux d₁ 0 (vMax asymBoomerangFlux d₁ 0 1) <
        sUpper asymBoomerangFlux d₁ 1 (vMax asymBoomerangFlux d₁ 0 1) := by
  have hf := fractionalFlowAssumptions_asymBoomerangFlux
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hR_lt : ∀ s ∈ Ioo (0 : ℝ) 1,
      raySlope asymBoomerangFlux d₁ s 1 < raySlope asymBoomerangFlux d₁ s 0 := by
    intro s hs
    rw [raySlope_apply, raySlope_apply]
    refine div_lt_div_of_pos_right ?_ (by linarith [hs.1])
    simp only [asymBoomerangFlux_apply, mobilityFlux_apply, asymBoomerangMobility_apply]
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have h1s2 : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs.2)
    exact div_lt_div_of_pos_left hs2 (by nlinarith) (by nlinarith)
  obtain ⟨hs₁_Ioo, _, _, _, _, _, hvTan1_eq⟩ := raySlope_unimodal hf hd1 hc1
  obtain ⟨_, _, _, _, hmono0, _⟩ := raySlope_unimodal hf hd1 hc0
  set s₁ := sTan asymBoomerangFlux d₁ 1
  set s₀ := sTan asymBoomerangFlux d₁ 0
  have hvTan1_lt_vTan0 : vTan asymBoomerangFlux d₁ 1 < vTan asymBoomerangFlux d₁ 0 :=
    hvTan1_eq ▸ (hR_lt s₁ hs₁_Ioo).trans_le
      (raySlope_le_vTan hf hd1 hc0 (Ioo_subset_Icc_self hs₁_Ioo))
  set vEnd := min (vTan asymBoomerangFlux d₁ 0) (vTan asymBoomerangFlux d₁ 1)
  have hvEnd_eq : vEnd = vTan asymBoomerangFlux d₁ 1 := min_eq_right hvTan1_lt_vTan0.le
  have hvEnd_gt1 : 1 / (1 + d₁) < vEnd := hvEnd_eq ▸ one_div_one_add_lt_vTan hf hd1 hc1
  have hvEnd_pos : 0 < vEnd := lt_trans (by positivity) hvEnd_gt1
  have hsU_eq : sUpper asymBoomerangFlux d₁ 1 vEnd = s₁ :=
    (sUpper_spec hf hd1 hc1 hvEnd_gt1.le hvEnd_eq.le).2.2.2.2.2.2 hvEnd_eq
  have hL0 := sLower_spec hf hd1 hc0 hvEnd_pos (hvEnd_eq.trans_lt hvTan1_lt_vTan0).le
  have hsL_lt_sU : sLower asymBoomerangFlux d₁ 0 vEnd < sUpper asymBoomerangFlux d₁ 1 vEnd := by
    rw [hsU_eq]
    rcases le_or_gt s₁ s₀ with hs10 | hs01
    · by_contra hle
      push Not at hle
      have hRL : raySlope asymBoomerangFlux d₁ (sLower asymBoomerangFlux d₁ 0 vEnd) 0 = vEnd := by
        rw [raySlope_apply, hL0.2.1, mul_div_cancel_right₀ _ (by linarith [hL0.1.1])]
      have hR1_gt : vEnd < raySlope asymBoomerangFlux d₁ s₁ 0 :=
        hvEnd_eq ▸ hvTan1_eq ▸ hR_lt s₁ hs₁_Ioo
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hR1_gt; linarith
      · linarith [hmono0 ⟨hs₁_Ioo.1.le, hs10⟩ ⟨hL0.1.1.le, hL0.1.2⟩ hlt]
    · exact hL0.1.2.trans_lt hs01
  obtain ⟨hcStar_Ioo, _, _, _, _⟩ := vMin_and_cStar_spec hf hd1
  obtain ⟨hvMin_lt_vMax, hvMax_le_vEnd, _⟩ :=
    vMax_spec hf hd1 hc0 hc1 hcStar_Ioo.1 hcStar_Ioo.2
  have hvMax_eq : vMax asymBoomerangFlux d₁ 0 1 = vEnd := by
    refine le_antisymm hvMax_le_vEnd ?_
    rw [vMax_def]
    refine le_csSup ⟨vEnd, fun _ ⟨hv, _⟩ ↦ hv.2⟩
      ⟨⟨(hvMin_lt_vMax.trans_le hvMax_le_vEnd).le, le_rfl⟩, hsL_lt_sU.le⟩
  exact ⟨hvMax_eq, classifyPortrait_eq_typeII_IV_of_vMax_eq hf hd1 hvMax_eq,
    hvMax_eq ▸ hsL_lt_sU⟩

end BoomerangModels

/-! ### 4. Concrete Adsorption & Capillary Pressure Witnesses -/

section ConcreteWitnesses

/-- Concave adsorption isotherm `a(c) = 2c - c²/2` on `[0, 1]`. -/
def modelAdsorption (c : ℝ) : ℝ := 2 * c - c ^ 2 / 2

theorem modelAdsorption_def : modelAdsorption = fun c : ℝ ↦ 2 * c - c ^ 2 / 2 := by rfl

@[simp]
theorem modelAdsorption_apply (c : ℝ) : modelAdsorption c = 2 * c - c ^ 2 / 2 := by rfl

/-- `modelAdsorption` satisfies all standing adsorption assumptions `(A1)`--`(A3)`. -/
theorem adsorptionAssumptions_modelAdsorption : AdsorptionAssumptions modelAdsorption := by
  rw [adsorptionAssumptions_iff]
  have hderiv : ∀ c : ℝ, HasDerivAt modelAdsorption (2 - c) c := fun c ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 c := by
      simpa using (hasDerivAt_id c).const_mul (2 : ℝ)
    exact h1.sub (((hasDerivAt_sq c).div_const (2 : ℝ)).congr_deriv (by ring))
  have hderiv_eq : deriv modelAdsorption = fun c : ℝ ↦ 2 - c := funext fun c ↦ (hderiv c).deriv
  have hpoly : ContDiff ℝ 2 modelAdsorption := by unfold modelAdsorption; fun_prop
  refine ⟨hpoly.contDiffOn, by norm_num [modelAdsorption_apply], fun c hc ↦ ?_, fun c _ ↦ ?_⟩
  · rw [(hderiv c).deriv]; linarith [hc.2]
  · rw [hderiv_eq]
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) c :=
      ((hasDerivAt_const c (2 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
    rw [h2.deriv]; norm_num

/-- Chord slope `d₁ = (a(1) - a(0)) / (1 - 0) = 3 / 2` for `modelAdsorption`. -/
theorem adsorptionChordSlope_modelAdsorption_one_zero :
    adsorptionChordSlope modelAdsorption 1 0 = 3 / 2 := by
  norm_num [adsorptionChordSlope_apply, modelAdsorption_apply]

/-- Constant unit capillary pressure function `A(s, c) = 1`. -/
def constOneCapillary (_ : ℝ × ℝ) : ℝ := 1

theorem constOneCapillary_def : constOneCapillary = fun _ : ℝ × ℝ ↦ (1 : ℝ) := by rfl

@[simp]
theorem constOneCapillary_apply (p : ℝ × ℝ) : constOneCapillary p = 1 := by rfl

/-- `constOneCapillary` satisfies all standing capillary pressure assumptions. -/
theorem capillaryAssumptions_constOne : CapillaryAssumptions constOneCapillary := by
  rw [capillaryAssumptions_iff]
  exact ⟨contDiffOn_const, fun _ _ ↦ zero_lt_one⟩

/-- Joint non-vacuity sanity check: both boomerang fluxes together with `modelAdsorption` and
`constOneCapillary` simultaneously satisfy all standing hypotheses and admit speed-compatible
Riemann wave decompositions. -/
theorem joint_nonvacuity_witnesses :
    (FractionalFlowAssumptions boomerangFlux ∧
      AdsorptionAssumptions modelAdsorption ∧
      CapillaryAssumptions constOneCapillary ∧
      ∃ sMinus sPlus v : ℝ,
        0 < v ∧ IsRiemannTripleCompatible boomerangFlux modelAdsorption sMinus sPlus v) ∧
    (FractionalFlowAssumptions asymBoomerangFlux ∧
      AdsorptionAssumptions modelAdsorption ∧
      CapillaryAssumptions constOneCapillary ∧
      ∃ sMinus sPlus v : ℝ,
        0 < v ∧ IsRiemannTripleCompatible asymBoomerangFlux modelAdsorption sMinus sPlus v) := by
  obtain ⟨sM1, sP1, v1, hv1, _, _, _, hc1⟩ :=
    prop_solution_RP fractionalFlowAssumptions_boomerangFlux adsorptionAssumptions_modelAdsorption
  obtain ⟨sM2, sP2, v2, hv2, _, _, _, hc2⟩ :=
    prop_solution_RP fractionalFlowAssumptions_asymBoomerangFlux
      adsorptionAssumptions_modelAdsorption
  exact ⟨⟨fractionalFlowAssumptions_boomerangFlux, adsorptionAssumptions_modelAdsorption,
    capillaryAssumptions_constOne, sM1, sP1, v1, hv1, hc1⟩,
    ⟨fractionalFlowAssumptions_asymBoomerangFlux, adsorptionAssumptions_modelAdsorption,
    capillaryAssumptions_constOne, sM2, sP2, v2, hv2, hc2⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2111_15001

end
