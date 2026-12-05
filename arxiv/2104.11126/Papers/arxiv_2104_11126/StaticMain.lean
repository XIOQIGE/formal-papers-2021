module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Papers.arxiv_2104_11126.PolytropicScale
public import Papers.arxiv_2104_11126.StaticBall
public import Papers.arxiv_2104_11126.StaticDynamics

/-!
# Static Self-Gravitating Polytropic Elastic Balls (Theorem `\label{maintheostatic}` & Conjecture 1)

Formalization of Section 4.1 (`\label{staticsec}`, lines 1823–1943, 2254–2267) of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`), covering:
* the polytropic static ball predicate `IsStaticPolyElasticBallOfType` (`P = \kappa / \gamma`),
  pressure sign characterization (`F_\mathrm{rad} > 0 \iff y > y_b`,
  `F_\mathrm{rad} = 0 \iff y = y_b`), and zero-boundary-shear equivalences
  (`\beta = 3 \frac{1-\nu}{1+\nu}\gamma \iff y_b = 0`);
* the open conjecture **Conjecture 1** (`\label{betastar}`, lines 1875–1885) as a named `Prop`
  predicate `StaticPolytropicExistenceConjecture`;
* **Theorem `\label{maintheostatic}`** (Type A under `\eqref{condgammabetaI}`, Type B under
  `\eqref{condgammabetaII}`, uniqueness, and tangential-vs-radial pressure bound `\eqref{es}`
  `p_\mathrm{rad}(r) \le p_\mathrm{tan}(r)` on `[0, R]`), proved from Proposition
  `\label{teoremone}` (`StaticDynamics.lean`), Lemma `\label{existencelemma}`
  (`PolytropicODEBoundary.lean`), and the general static truncation theorem (`StaticBall.lean`);
* concrete intended-domain non-vacuity witnesses for both Type A and Type B regimes (including
  both branches `0 < \gamma \le \beta < 1` and `\beta < \gamma \le 1` of `\eqref{condgammabetaII}`).

## Main declarations

* `IsStaticPolyElasticBallOfType`, `IsStaticPolyElasticBall`, `polyFRad_pos_and_zero_iff`,
  `poly_zero_boundary_shear_iff`, `StaticPolytropicExistenceConjecture`.
* `maintheostatic_condI_admissible`, `maintheostatic_condII_boundaryShear`,
  `existsUnique_staticPolyBoundaryRadius_of_lt_top`,
  `existsUnique_staticPolyBoundaryRadius_of_tendsto_atTop`.
* `existsUnique_staticPolyBall_typeA`, `existsUnique_staticPolyBall_typeB`, `maintheostatic`.
* `maintheostatic_typeA_nonvacuous`, `maintheostatic_typeB_posBeta_nonvacuous`,
  `maintheostatic_typeB_negBeta_nonvacuous`.

## Source correspondence

* `Polytropic_prestressed12.tex` §4 (`\label{pressures}`, lines 1823–1840).
* `Polytropic_prestressed12.tex` §4.1 (`\label{staticsec}`, Conjecture 1 `\label{betastar}`,
  Theorem `\label{maintheostatic}`, lines 1846–1937) and Appendix proof of Theorem
  `\label{maintheostatic}`
  (lines 2254–2267).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2104_11126

/-! ### 1. Polytropic Static Ball Predicates, Pressure Characterization, and Conjecture 1 -/

section PolytropicStaticDefs

/-- Static self-gravitating polytropic elastic ball of type `ty ∈ {typeA, typeB}`, central
dimensionless density `δc`, and radius `R`, with constitutive function
`(polyPRad κ ν γ β, polyPTan κ ν γ β)` and reference pressure `P = κ / γ` (`§4`, lines 1824–1836;
Definition `\label{typeballdef}`). -/
def IsStaticPolyElasticBallOfType (ty : StaticBallType) (G K κ ν γ β δc R : ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  IsStaticElasticBallOfType ty G K (κ / γ) δc R
    (polyPRad κ ν γ β) (polyPTan κ ν γ β) rho pRad pTan u

/-- Defining equation for `IsStaticPolyElasticBallOfType`. -/
theorem isStaticPolyElasticBallOfType_def (ty : StaticBallType) (G K κ ν γ β δc R : ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsStaticPolyElasticBallOfType ty G K κ ν γ β δc R rho pRad pTan u ↔
      IsStaticElasticBallOfType ty G K (κ / γ) δc R
        (polyPRad κ ν γ β) (polyPTan κ ν γ β) rho pRad pTan u := Iff.rfl

/-- Existence of a static self-gravitating polytropic elastic ball (of either Type A or Type B) for
parameters `(G, K, κ, ν, γ, β)` and central dimensionless density `δc`. -/
def IsStaticPolyElasticBall (G K κ ν γ β δc : ℝ) : Prop :=
  ∃ (ty : StaticBallType) (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
    IsStaticPolyElasticBallOfType ty G K κ ν γ β δc R rho pRad pTan u

/-- Defining equation for `IsStaticPolyElasticBall`. -/
theorem isStaticPolyElasticBall_def (G K κ ν γ β δc : ℝ) :
    IsStaticPolyElasticBall G K κ ν γ β δc ↔
      ∃ (ty : StaticBallType) (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
        IsStaticPolyElasticBallOfType ty G K κ ν γ β δc R rho pRad pTan u := Iff.rfl

/-- Positivity of the static ODE constant `\theta` (`\eqref{deftheta}`) for `G, K, \kappa > 0` and
`-1 < \nu < 1`. -/
theorem polyTheta_pos_of_lt_one {G K κ ν : ℝ} (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ)
    (hν1 : -1 < ν) (hν2 : ν < 1) : 0 < polyTheta G K κ ν := by
  rw [polyTheta_def]
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hpi := Real.pi_pos
  positivity

/-- Sign and root characterization of the polytropic radial pressure `F_\mathrm{rad}(\delta, \eta)`
(`\eqref{pressures}`, lines 1831–1836) for `δ > 0`, `η > 0`, and admissible `(ν, γ, β)`:
`F_\mathrm{rad}(\delta, \eta) > 0 \iff \delta / \eta > y_b` and
`F_\mathrm{rad}(\delta, \eta) = 0 \iff \delta / \eta = y_b`. -/
theorem polyFRad_pos_and_zero_iff {κ ν γ β δ η : ℝ} (hκ : 0 < κ)
    (hadm : polyAdmissible ν γ β) (hδ : 0 < δ) (hη : 0 < η) :
    (0 < polyFRad κ ν γ β δ η ↔ polyBoundaryShear ν γ β < δ / η) ∧
      (polyFRad κ ν γ β δ η = 0 ↔ δ / η = polyBoundaryShear ν γ β) := by
  have hyb_nn : 0 ≤ polyBoundaryShear ν γ β := (polyBoundaryShear_mem_Ico hadm).1
  have h1ν : 0 < 1 + ν := by linarith [hadm.1]
  have h1mν : 0 < 1 - ν := by linarith [hadm.2.1]
  have hγ : 0 < γ := hadm.2.2.1
  have hβ0 : β ≠ 0 := hadm.2.2.2.1
  have hy_pos : 0 < δ / η := div_pos hδ hη
  have hC : 0 < 3 * κ * ((1 - ν) / (1 + ν)) * η ^ γ := by
    have := Real.rpow_pos_of_pos hη γ; positivity
  have hrew : polyFRad κ ν γ β δ η =
      (3 * κ * ((1 - ν) / (1 + ν)) * η ^ γ) *
        (((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) / β) := by
    rw [polyFRad_eq]; ring
  rw [hrew]
  constructor
  · rw [mul_pos_iff_of_pos_left hC]
    rcases lt_or_gt_of_ne hβ0 with hβneg | hβpos
    · have hdiv : 0 < ((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) / β ↔
          (δ / η) ^ β < polyBoundaryShear ν γ β ^ β := by
        constructor
        · intro hq
          by_contra hge; push Not at hge
          have hle : ((δ / η) ^ β - polyBoundaryShear ν γ β ^ β) / β ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) hβneg.le
          linarith
        · intro hlt
          exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) hβneg
      rw [hdiv]
      have hyb_pos : 0 < polyBoundaryShear ν γ β := by
        refine lt_of_le_of_ne hyb_nn fun h0 ↦ ?_
        have heq := (polyBoundaryShear_eq_zero_iff hadm).1 h0.symm
        have hrhs_pos : 0 < 3 * ((1 - ν) / (1 + ν)) * γ := by positivity
        linarith
      exact ⟨fun hpow ↦ by
          by_contra hle; push Not at hle
          exact not_le_of_gt hpow (Real.rpow_le_rpow_of_nonpos hy_pos hle hβneg.le),
        fun hlt ↦ Real.rpow_lt_rpow_of_neg hyb_pos hlt hβneg⟩
    · rw [div_pos_iff_of_pos_right hβpos, sub_pos,
        Real.rpow_lt_rpow_iff hyb_nn hy_pos.le hβpos]
  · rw [mul_eq_zero, or_iff_right hC.ne', div_eq_zero_iff, or_iff_left hβ0, sub_eq_zero,
      Real.rpow_left_inj hy_pos.le hyb_nn hβ0]

/-- Zero-boundary-shear characterization (`§4`, lines 1837–1840): for admissible `(ν, γ, β)` with
`β > 0` and `η > 0`, `y_b = 0` iff `β = 3 * ((1 - ν) / (1 + ν)) * γ`, in which case
`F_\mathrm{rad}(0, \eta) = F_\mathrm{tan}(0, \eta) = 0`. -/
theorem poly_zero_boundary_shear_iff {κ ν γ β : ℝ} (η : ℝ) (hadm : polyAdmissible ν γ β)
    (hβpos : 0 < β) :
    (polyBoundaryShear ν γ β = 0 ↔ β = 3 * ((1 - ν) / (1 + ν)) * γ) ∧
      (polyBoundaryShear ν γ β = 0 →
        polyFRad κ ν γ β 0 η = 0 ∧ polyFTan κ ν γ β 0 η = 0) := by
  refine ⟨polyBoundaryShear_eq_zero_iff hadm, fun hyb ↦ ?_⟩
  have h1ν : 1 + ν ≠ 0 := by linarith [hadm.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [hadm.2.1]
  have hβ_eq : β = 3 * ((1 - ν) / (1 + ν)) * γ := (polyBoundaryShear_eq_zero_iff hadm).mp hyb
  have hFRad : polyFRad κ ν γ β 0 η = 0 := by
    rw [polyFRad_eq, zero_div, hyb, Real.zero_rpow hβpos.ne']
    ring
  have hQ0 : polyQ ν γ β 0 = 0 := by
    rw [polyQ_def, ite_eq_right zero_ne_one]
    by_cases h1 : β = 1
    · subst h1
      rw [ite_eq_left rfl, zero_mul, zero_div, mul_zero, zero_add]
      field_simp [h1ν] at hβ_eq ⊢; linarith
    · have hβm1 : β - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [ite_eq_right h1, Real.zero_rpow hβpos.ne', sub_zero, div_one, mul_one]
      field_simp [h1ν, hβpos.ne', hβm1] at hβ_eq ⊢; nlinarith
  have hFTan : polyFTan κ ν γ β 0 η = 0 := by
    rw [polyFTan_eq h1ν h1mν, zero_div, hyb, Real.zero_rpow hβpos.ne', hQ0]
    ring
  exact ⟨hFRad, hFTan⟩

/-- **Conjecture 1** (`Polytropic_prestressed12.tex`, lines 1875–1885):
open conjecture characterizing the exact `(γ, β)` parameter domain on which static self-gravitating
polytropic elastic balls exist in terms of threshold curves `γ_⋆(ν)` and `β_⋆(ν, γ)`. Formalized
strictly as a `Prop` definition (never assumed as an axiom). -/
def StaticPolytropicExistenceConjecture : Prop :=
  ∃ (γ_star : ℝ → ℝ) (β_star : ℝ → ℝ → ℝ),
    (∀ ν ∈ Set.Ioo (-1 : ℝ) (1 / 2),
      0 < γ_star ν ∧
      β_star ν (γ_star ν) = 3 * ((1 - ν) / (1 + ν)) * γ_star ν ∧
      ∀ γ ∈ Set.Ioo 0 (γ_star ν), β_star ν γ < 3 * ((1 - ν) / (1 + ν)) * γ) ∧
    ∀ (G K κ δc : ℝ), 0 < G → 0 < K → 0 < κ → 0 < δc →
      ∀ ν ∈ Set.Ioo (-1 : ℝ) (1 / 2), ∀ γ > 0, ∀ β : ℝ,
        β ≠ 0 → β ≤ 3 * ((1 - ν) / (1 + ν)) * γ →
          (IsStaticPolyElasticBall G K κ ν γ β δc ↔
            (γ ≤ γ_star ν ∧ β < β_star ν γ) ∨
            (γ_star ν < γ ∧ β ≤ 3 * ((1 - ν) / (1 + ν)) * γ))

/-- Defining equation for `StaticPolytropicExistenceConjecture`. -/
theorem staticPolytropicExistenceConjecture_def :
    StaticPolytropicExistenceConjecture ↔
      ∃ (γ_star : ℝ → ℝ) (β_star : ℝ → ℝ → ℝ),
        (∀ ν ∈ Set.Ioo (-1 : ℝ) (1 / 2),
          0 < γ_star ν ∧
          β_star ν (γ_star ν) = 3 * ((1 - ν) / (1 + ν)) * γ_star ν ∧
          ∀ γ ∈ Set.Ioo 0 (γ_star ν), β_star ν γ < 3 * ((1 - ν) / (1 + ν)) * γ) ∧
        ∀ (G K κ δc : ℝ), 0 < G → 0 < K → 0 < κ → 0 < δc →
          ∀ ν ∈ Set.Ioo (-1 : ℝ) (1 / 2), ∀ γ > 0, ∀ β : ℝ,
            β ≠ 0 → β ≤ 3 * ((1 - ν) / (1 + ν)) * γ →
              (IsStaticPolyElasticBall G K κ ν γ β δc ↔
                (γ ≤ γ_star ν ∧ β < β_star ν γ) ∨
                (γ_star ν < γ ∧ β ≤ 3 * ((1 - ν) / (1 + ν)) * γ)) := Iff.rfl

end PolytropicStaticDefs

/-! ### 2. Admissibility and Unique First Boundary Radius in Regimes I and II -/

section BoundaryRadius

/-- Under `\eqref{condgammabetaI}` (`\gamma > 2`, `1 < \beta \le \gamma`) and `\nu \in (-1, 1/2)`,
`(ν, γ, β)` is polytropically admissible with strictly positive boundary shear `y_b ∈ (0, 1)`. -/
theorem maintheostatic_condI_admissible {ν γ β : ℝ} (hν1 : -1 < ν) (hν2 : ν < 1 / 2)
    (hγ : 2 < γ) (hβ1 : 1 < β) (hβγ : β ≤ γ) :
    polyAdmissible ν γ β ∧ polyBoundaryShear ν γ β ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1ν : 0 < 1 + ν := by linarith
  have hfrac : 1 < 3 * ((1 - ν) / (1 + ν)) := by
    rw [← mul_div_assoc, one_lt_div h1ν]; linarith
  have hβlt : β < 3 * ((1 - ν) / (1 + ν)) * γ := by nlinarith
  have hadm : polyAdmissible ν γ β :=
    ⟨hν1, hν2.le, by linarith, by linarith, hβlt.le⟩
  have hyb_mem := polyBoundaryShear_mem_Ico hadm
  have hyb_ne : polyBoundaryShear ν γ β ≠ 0 := fun h0 ↦ by
    have := (polyBoundaryShear_eq_zero_iff hadm).mp h0; linarith
  exact ⟨hadm, lt_of_le_of_ne hyb_mem.1 hyb_ne.symm, hyb_mem.2⟩

/-- Under standing polytropic admissibility (`\eqref{ystarpos}`) and `\eqref{condgammabetaII}`,
`0 < y_P < y_b < 1`. Moreover, on the second branch `\beta < \gamma \le 1` with `\nu \in (-1, 1/2)`
and `\gamma > 0`, `\beta \le 3 \frac{1-\nu}{1+\nu}\gamma` holds automatically. -/
theorem maintheostatic_condII_boundaryShear {ν γ β : ℝ} (hadm : polyAdmissible ν γ β)
    (hcase : (0 < γ ∧ γ ≤ β ∧ β < 1) ∨ (β < γ ∧ γ ≤ 1))
    (hyP_lt : (4 - 3 * γ) / (3 * (2 - γ)) <
      (1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν))) ^ (1 / β)) :
    staticEqY γ < polyBoundaryShear ν γ β ∧ polyBoundaryShear ν γ β ∈ Set.Ioo (0 : ℝ) 1 := by
  have hγ1 : γ ≤ 1 := by rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hyP_mem := staticEqY_mem_Ioo hγ1
  have hyb_mem := polyBoundaryShear_mem_Ico hadm
  have hlt : staticEqY γ < polyBoundaryShear ν γ β := by
    simpa [staticEqY_def, polyBoundaryShear_def] using hyP_lt
  exact ⟨hlt, hyP_mem.1.trans hlt, hyb_mem.2⟩

/-- Helper finding the unique first radius `R > 0` where a continuous function `y` with `y(0) = 1`
crosses `y_b ∈ (0, 1)` on `[0, R₀)`. -/
private lemma existsUnique_first_crossing_lt {R₀ y_b : ℝ} {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Ico 0 R₀)) (hy0 : y 0 = 1)
    (hyb : y_b ∈ Set.Ioo (0 : ℝ) 1) (hex : ∃ r₁ ∈ Set.Ioo 0 R₀, y r₁ < y_b) :
    ∃! R : ℝ, R ∈ Set.Ioo 0 R₀ ∧ y R = y_b ∧ ∀ r ∈ Set.Ico 0 R, y_b < y r := by
  obtain ⟨r₁, hr₁_mem, hr₁_lt⟩ := hex
  let S : Set ℝ := {r ∈ Set.Icc 0 r₁ | y r ≤ y_b}
  have hy_Icc : ContinuousOn y (Set.Icc 0 r₁) :=
    hy_cont.mono fun r hr ↦ ⟨hr.1, hr.2.trans_lt hr₁_mem.2⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hy_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ hr ↦ hr.1)
  obtain ⟨R, hRS, hRmin⟩ := hS_comp.exists_isMinOn ⟨r₁, ⟨hr₁_mem.1.le, le_rfl⟩, hr₁_lt.le⟩
    continuousOn_id
  have hR_pos : 0 < R := lt_of_le_of_ne hRS.1.1 fun h0 ↦ by
    have := hRS.2; rw [← h0, hy0] at this; linarith [hyb.2]
  have hR_lt : R < R₀ := hRS.1.2.trans_lt hr₁_mem.2
  have hgt_left : ∀ r ∈ Set.Ico 0 R, y_b < y r := fun r hr ↦ by
    by_contra hle; push Not at hle
    have hmin : R ≤ r := hRmin ⟨⟨hr.1, hr.2.le.trans hRS.1.2⟩, hle⟩
    linarith [hr.2]
  have hyR_ge : y_b ≤ y R := by
    have hcontR : ContinuousWithinAt y (Set.Ioo 0 R) R :=
      (hy_cont.continuousAt (Ico_mem_nhds hR_pos hR_lt)).continuousWithinAt
    have hlim : Tendsto y (𝓝[<] R) (𝓝 (y R)) := by
      have hnhds : 𝓝[Set.Ioo 0 R] R = 𝓝[<] R := by
        rw [← Set.Ioi_inter_Iio, Set.inter_comm,
          nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds hR_pos))]
      rw [← hnhds]; exact hcontR.tendsto
    exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hR_pos)
      fun r hr ↦ (hgt_left r ⟨hr.1.le, hr.2⟩).le)
  have hyR : y R = y_b := le_antisymm hRS.2 hyR_ge
  refine ⟨R, ⟨⟨hR_pos, hR_lt⟩, hyR, hgt_left⟩, ?_⟩
  rintro R' ⟨hR'Ioo, hR'eq, hR'gt⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hgt_left R' ⟨hR'Ioo.1.le, hlt⟩, hR'eq]
  · linarith [hR'gt R ⟨hR_pos.le, hgt⟩, hyR]

/-- Existence and uniqueness of the first boundary radius `R ∈ (0, R₀)` solving `y(R) = y_b` for a
maximal static polytropic radial solution with finite `R_max = R₀` and `y_b ∈ (0, 1)`. -/
theorem existsUnique_staticPolyBoundaryRadius_of_lt_top {γ β θ δc R₀ y_b : ℝ} {δ : ℝ → ℝ}
    (hβ0 : β ≠ 0) (hθ : 0 < θ) (hyb : y_b ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaximalPolyRadialSol γ β θ 0 δc (R₀ : WithTop ℝ) δ) :
    ∃! R : ℝ, R ∈ Set.Ioo 0 R₀ ∧
      δ R / avgDensityStatic δ R = y_b ∧
      ∀ r ∈ Set.Ico 0 R, y_b < δ r / avgDensityStatic δ r := by
  have hsol := hmax.1.1
  have hR₀ : 0 < R₀ := WithTop.coe_pos.mp hsol.1
  have hy_lim := (hmax.tendsto_zero_of_lt_top hβ0 hθ le_rfl).2.2
  obtain ⟨r₁, hr₁_lt, hr₁_mem⟩ :=
    ((hy_lim.eventually (Iio_mem_nhds hyb.1)).and (Ioo_mem_nhdsLT hR₀)).exists
  have hy_cont : ContinuousOn (fun r ↦ δ r / avgDensityStatic δ r) (Set.Ico 0 R₀) :=
    ContinuousOn.div (by simpa [staticInterval_coe] using hsol.2.1)
      (by simpa [staticInterval_coe] using hsol.continuousOn_avgDensityStatic)
      fun r hr ↦ (hsol.avgDensityStatic_pos (by simpa [staticInterval_coe] using hr)).ne'
  have hy0 : δ 0 / avgDensityStatic δ 0 = 1 := by
    rw [avgDensityStatic_zero, div_self hsol.pos_zero.ne']
  exact existsUnique_first_crossing_lt hy_cont hy0 hyb ⟨r₁, hr₁_mem, hr₁_lt⟩

/-- Existence and uniqueness of the first boundary radius `R ∈ (0, ∞)` solving `y(R) = y_b` for a
global static polytropic radial solution (`R_max = ⊤`) whose shear ratio `y(r)` converges as
`r → ∞` to a limit `y_∞ < y_b < 1`. -/
theorem existsUnique_staticPolyBoundaryRadius_of_tendsto_atTop {γ β θ δc y_inf y_b : ℝ}
    {δ : ℝ → ℝ} (hy_lim : Tendsto (fun r ↦ δ r / avgDensityStatic δ r) atTop (𝓝 y_inf))
    (hy_lt : y_inf < y_b) (hyb : y_b ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaximalPolyRadialSol γ β θ 0 δc ⊤ δ) :
    ∃! R : ℝ, 0 < R ∧
      δ R / avgDensityStatic δ R = y_b ∧
      ∀ r ∈ Set.Ico 0 R, y_b < δ r / avgDensityStatic δ r := by
  have hsol := hmax.1.1
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hy_lim.eventually (Iio_mem_nhds hy_lt))).exists
  let R₀ : ℝ := r₁ + 1
  have hy_cont : ContinuousOn (fun r ↦ δ r / avgDensityStatic δ r) (Set.Ici 0) :=
    ContinuousOn.div (by simpa [staticInterval_top] using hsol.2.1)
      (by simpa [staticInterval_top] using hsol.continuousOn_avgDensityStatic)
      fun r hr ↦ (hsol.avgDensityStatic_pos (by simpa [staticInterval_top] using hr)).ne'
  have hy0 : δ 0 / avgDensityStatic δ 0 = 1 := by
    rw [avgDensityStatic_zero, div_self hsol.pos_zero.ne']
  obtain ⟨R, ⟨hR_Ioo, hyR, hgt⟩, _⟩ := existsUnique_first_crossing_lt (R₀ := R₀)
    (hy_cont.mono fun r hr ↦ hr.1) hy0 hyb ⟨r₁, ⟨hr₁_gt, by dsimp [R₀]; linarith⟩, hr₁_lt⟩
  refine ⟨R, ⟨hR_Ioo.1, hyR, hgt⟩, ?_⟩
  rintro R' ⟨hR'pos, hR'eq, hR'gt⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · linarith [hgt R' ⟨hR'pos.le, hlt⟩, hR'eq]
  · linarith [hR'gt R ⟨hR_Ioo.1.le, hgt'⟩, hyR]

end BoundaryRadius

/-! ### 3. Proof of Theorem `\label{maintheostatic}` (Type A, Type B, and `p_rad ≤ p_tan`) -/

section MainTheoremStatic

/-- Core assembly helper: given admissible `(ν, γ, β)`, a maximal polytropic radial solution
`(R_max, δ)` with type `ty`, and a boundary radius `R > 0` (`R < R_max`) where `y(R) = y_b` and
`y > y_b` on `[0, R)`, constructs the unique static self-gravitating polytropic elastic ball of
type `ty` and proves `pRad ≤ pTan` on `[0, R]`. -/
private lemma build_unique_staticPolyBall {ty : StaticBallType} {G K κ ν γ β δc R : ℝ}
    {R_max : WithTop ℝ} {δ : ℝ → ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hadm : polyAdmissible ν γ β)
    (hmax : IsMaximalPolyRadialSol γ β (polyTheta G K κ ν) 0 δc R_max δ)
    (hty : ty.matchesMaxRadius R_max) (hRpos : 0 < R) (hRlt : (R : WithTop ℝ) < R_max)
    (hyR : δ R / avgDensityStatic δ R = polyBoundaryShear ν γ β)
    (hy_gt : ∀ r ∈ Set.Ico 0 R, polyBoundaryShear ν γ β < δ r / avgDensityStatic δ r) :
    ∃ (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType ty G K κ ν γ β δc R rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = K * δc) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) ∧
      ∀ (ty' : StaticBallType) (R' : ℝ) (rho' pRad' pTan' u' : ℝ → ℝ → ℝ),
        IsStaticPolyElasticBallOfType ty' G K κ ν γ β δc R' rho' pRad' pTan' u' →
        ty' = ty ∧ R' = R ∧ ∀ t ≥ 0, ∀ r ≥ 0,
          rho' t r = rho t r ∧ pRad' t r = pRad t r ∧
          pTan' t r = pTan t r ∧ u' t r = u t r := by
  have hel := isElasticConstitutive_poly hκ hadm
  have hBE := satisfiesWeakBakerEricksen_poly hκ hadm
  have hP : 0 ≤ κ / γ := div_nonneg hκ.le hadm.2.2.1.le
  have hadiag : ∀ d > 0, 0 < aHat (polyPRad κ ν γ β) d d := fun d hd ↦ by
    rw [aHat_def]
    exact partialDelta_polyPRad_pos hκ hadm hd hd
  have hmax_el : IsMaximalStaticElasticSol G K (polyPRad κ ν γ β) (polyPTan κ ν γ β) δc R_max δ :=
    (isMaximalStaticElasticSol_poly_iff hκ hadm).mpr hmax
  have hsol := hmax.1.1
  have hpRad_pos : ∀ r ∈ Set.Ico 0 R,
      0 < κ / γ + polyPRad κ ν γ β (δ r) (avgDensityStatic δ r) := by
    intro r hr
    have hrm : r ∈ staticInterval R_max :=
      ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hRlt.le⟩
    rw [← polyFRad_def]
    exact (polyFRad_pos_and_zero_iff hκ hadm (hsol.2.2.2.1 r hrm)
      (hsol.avgDensityStatic_pos hrm)).1.mpr (hy_gt r hr)
  have hpRad_zero : κ / γ + polyPRad κ ν γ β (δ R) (avgDensityStatic δ R) = 0 := by
    have hRm : R ∈ staticInterval R_max := ⟨hRpos.le, hRlt⟩
    rw [← polyFRad_def]
    exact (polyFRad_pos_and_zero_iff hκ hadm (hsol.2.2.2.1 R hRm)
      (hsol.avgDensityStatic_pos hRm)).2.mpr hyR
  have hball : IsStaticPolyElasticBallOfType ty G K κ ν γ β δc R
      (staticTruncRho K R δ) (staticTruncPRad (κ / γ) R (polyPRad κ ν γ β) δ)
      (staticTruncPTan (κ / γ) R (polyPTan κ ν γ β) δ) staticTruncU :=
    isStaticElasticBallOfType_of_truncation_of_weakBakerEricksen hel hG hK hP hadiag hBE
      hmax_el hty hRpos hRlt hpRad_pos hpRad_zero
  refine ⟨staticTruncRho K R δ, staticTruncPRad (κ / γ) R (polyPRad κ ν γ β) δ,
    staticTruncPTan (κ / γ) R (polyPTan κ ν γ β) δ, staticTruncU,
    hball, fun t _ ↦ ?_, fun t _ r hr ↦ ?_,
    fun ty' R' rho' pRad' pTan' u' hball' ↦ isStaticElasticBallOfType_unique hball' hball⟩
  · rw [staticTruncRho_of_le hRpos.le, hmax.2.1]
  · have hrm : r ∈ staticInterval R_max :=
      ⟨hr.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr.2) hRlt⟩
    rw [staticTruncPRad_of_le hr.2, staticTruncPTan_of_le hr.2]
    linarith [hmax_el.1.1.pRad_le_pTan hel hG hK hadiag hBE r hrm]

/-- **Theorem `\label{maintheostatic}` (Type A branch, `\eqref{condgammabetaI}`)**:
for `G, K, κ, δc > 0`, `-1 < ν < 1 / 2`, `γ > 2`, and `1 < β ≤ γ`, there exists a unique static
self-gravitating polytropic elastic ball, which has Type A (`R_max < ∞`), central density
`ρ(t, 0) = K δc`, and satisfies `p_rad(t, r) ≤ p_tan(t, r)` for all `r ∈ [0, R]`. -/
theorem existsUnique_staticPolyBall_typeA {G K κ ν γ β δc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hδc : 0 < δc)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hγ : 2 < γ) (hβ1 : 1 < β) (hβγ : β ≤ γ) :
    ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType .typeA G K κ ν γ β δc R rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = K * δc) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) ∧
      ∀ (ty' : StaticBallType) (R' : ℝ) (rho' pRad' pTan' u' : ℝ → ℝ → ℝ),
        IsStaticPolyElasticBallOfType ty' G K κ ν γ β δc R' rho' pRad' pTan' u' →
        ty' = .typeA ∧ R' = R ∧ ∀ t ≥ 0, ∀ r ≥ 0,
          rho' t r = rho t r ∧ pRad' t r = pRad t r ∧
          pTan' t r = pTan t r ∧ u' t r = u t r := by
  obtain ⟨hadm, hyb⟩ := maintheostatic_condI_admissible hν1 hν2 hγ hβ1 hβγ
  have hθ := polyTheta_pos_of_lt_one hG hK hκ hν1 (by linarith)
  have hβ0 : β ≠ 0 := hadm.2.2.2.1
  obtain ⟨R_max, _, δ, hmax, _⟩ :=
    existsUnique_maximalPolyRadialSol (γ := γ) (β := β) (θ := polyTheta G K κ ν) (α := 0) hβ0 hδc
  have hfin : R_max < ⊤ := teoremone_partA hγ hβ1 hβγ hθ hδc hmax
  cases R_max with
  | top => exact (lt_irrefl ⊤ hfin).elim
  | coe R₀ =>
    obtain ⟨R, ⟨hR_Ioo, hyR, hy_gt⟩, _⟩ :=
      existsUnique_staticPolyBoundaryRadius_of_lt_top hβ0 hθ hyb hmax
    obtain ⟨rho, pRad, pTan, u, hball, hcent, hle, huniq⟩ :=
      build_unique_staticPolyBall (ty := .typeA) hG hK hκ hadm hmax
        (WithTop.coe_lt_top R₀) hR_Ioo.1 (WithTop.coe_lt_coe.mpr hR_Ioo.2) hyR hy_gt
    exact ⟨R, rho, pRad, pTan, u, hball, hcent, hle, huniq⟩

/-- **Theorem `\label{maintheostatic}` (Type B branch, `\eqref{condgammabetaII}`)**:
for `G, K, κ, δc > 0`, `-1 < ν < 1 / 2`, admissible `(ν, γ, β)` satisfying
`0 < γ ≤ β < 1` or `β < γ ≤ 1` and
`(4 - 3γ) / (3(2 - γ)) < (1 - (β / (3γ))((1 + ν) / (1 - ν))) ^ (1 / β)`, there exists a unique
static self-gravitating polytropic elastic ball, which has Type B (`R_max = ∞`), central density
`ρ(t, 0) = K δc`, and satisfies `p_rad(t, r) ≤ p_tan(t, r)` for all `r ∈ [0, R]`. -/
theorem existsUnique_staticPolyBall_typeB {G K κ ν γ β δc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hδc : 0 < δc)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2)
    (hadm : polyAdmissible ν γ β)
    (hcase : (0 < γ ∧ γ ≤ β ∧ β < 1) ∨ (β < γ ∧ γ ≤ 1))
    (hyP_lt : (4 - 3 * γ) / (3 * (2 - γ)) <
      (1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν))) ^ (1 / β)) :
    ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType .typeB G K κ ν γ β δc R rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = K * δc) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) ∧
      ∀ (ty' : StaticBallType) (R' : ℝ) (rho' pRad' pTan' u' : ℝ → ℝ → ℝ),
        IsStaticPolyElasticBallOfType ty' G K κ ν γ β δc R' rho' pRad' pTan' u' →
        ty' = .typeB ∧ R' = R ∧ ∀ t ≥ 0, ∀ r ≥ 0,
          rho' t r = rho t r ∧ pRad' t r = pRad t r ∧
          pTan' t r = pTan t r ∧ u' t r = u t r := by
  obtain ⟨hy_lt, hyb⟩ := maintheostatic_condII_boundaryShear hadm hcase hyP_lt
  have hθ := polyTheta_pos_of_lt_one hG hK hκ hν1 (by linarith)
  have hβ0 : β ≠ 0 := hadm.2.2.2.1
  obtain ⟨R_max, _, δ, hmax, _⟩ :=
    existsUnique_maximalPolyRadialSol (γ := γ) (β := β) (θ := polyTheta G K κ ν) (α := 0) hβ0 hδc
  obtain ⟨hRtop, hy_lim⟩ := teoremone_partB hβ0 hθ hcase hmax
  subst hRtop
  obtain ⟨R, ⟨hRpos, hyR, hy_gt⟩, _⟩ :=
    existsUnique_staticPolyBoundaryRadius_of_tendsto_atTop hy_lim hy_lt hyb hmax
  obtain ⟨rho, pRad, pTan, u, hball, hcent, hle, huniq⟩ :=
    build_unique_staticPolyBall (ty := .typeB) hG hK hκ hadm hmax
      rfl hRpos (WithTop.coe_lt_top R) hyR hy_gt
  exact ⟨R, rho, pRad, pTan, u, hball, hcent, hle, huniq⟩

/-- **Theorem `\label{maintheostatic}`** (`Polytropic_prestressed12.tex`, lines 1917–1933,
2254–2267): combined statement of both Type A (`\eqref{condgammabetaI}`) and Type B
(`\eqref{condgammabetaII}`) existence, uniqueness, central density `ρ(t, 0) = K δc`, and pressure
anisotropy bound `p_rad(t, r) ≤ p_tan(t, r)` on `[0, R]` (`\eqref{es}`). -/
theorem maintheostatic {G K κ ν δc : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hδc : 0 < δc)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) :
    (∀ γ β : ℝ, 2 < γ → 1 < β → β ≤ γ →
      ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
        IsStaticPolyElasticBallOfType .typeA G K κ ν γ β δc R rho pRad pTan u ∧
        (∀ t ≥ 0, rho t 0 = K * δc) ∧
        (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) ∧
        ∀ (ty' : StaticBallType) (R' : ℝ) (rho' pRad' pTan' u' : ℝ → ℝ → ℝ),
          IsStaticPolyElasticBallOfType ty' G K κ ν γ β δc R' rho' pRad' pTan' u' →
          ty' = .typeA ∧ R' = R ∧ ∀ t ≥ 0, ∀ r ≥ 0,
            rho' t r = rho t r ∧ pRad' t r = pRad t r ∧
            pTan' t r = pTan t r ∧ u' t r = u t r) ∧
    (∀ γ β : ℝ, polyAdmissible ν γ β →
      ((0 < γ ∧ γ ≤ β ∧ β < 1) ∨ (β < γ ∧ γ ≤ 1)) →
      (4 - 3 * γ) / (3 * (2 - γ)) <
        (1 - (β / (3 * γ)) * ((1 + ν) / (1 - ν))) ^ (1 / β) →
      ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
        IsStaticPolyElasticBallOfType .typeB G K κ ν γ β δc R rho pRad pTan u ∧
        (∀ t ≥ 0, rho t 0 = K * δc) ∧
        (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) ∧
        ∀ (ty' : StaticBallType) (R' : ℝ) (rho' pRad' pTan' u' : ℝ → ℝ → ℝ),
          IsStaticPolyElasticBallOfType ty' G K κ ν γ β δc R' rho' pRad' pTan' u' →
          ty' = .typeB ∧ R' = R ∧ ∀ t ≥ 0, ∀ r ≥ 0,
            rho' t r = rho t r ∧ pRad' t r = pRad t r ∧
            pTan' t r = pTan t r ∧ u' t r = u t r) :=
  ⟨fun _ _ hγ hβ1 hβγ ↦ existsUnique_staticPolyBall_typeA hG hK hκ hδc hν1 hν2 hγ hβ1 hβγ,
   fun _ _ hadm hcase hyP_lt ↦
    existsUnique_staticPolyBall_typeB hG hK hκ hδc hν1 hν2 hadm hcase hyP_lt⟩

end MainTheoremStatic

/-! ### 4. Intended-Domain Non-Vacuity Witnesses for Theorem `\label{maintheostatic}` -/

section NonVacuity

/-- **Intended-domain non-vacuity for Theorem `\label{maintheostatic}` (Type A)**:
at `(G, K, κ, ν, γ, β, δc) = (1, 1, 1, 1/4, 3, 2, 1)`, a unique Type A static self-gravitating
polytropic elastic ball exists and satisfies `p_rad ≤ p_tan` on `[0, R]`. -/
theorem maintheostatic_typeA_nonvacuous :
    ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType .typeA 1 1 1 (1 / 4) 3 2 1 R rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = 1) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) := by
  obtain ⟨R, rho, pRad, pTan, u, hball, hcent, hle, _⟩ :=
    existsUnique_staticPolyBall_typeA (G := 1) (K := 1) (κ := 1) (δc := 1)
      (ν := 1 / 4) (γ := 3) (β := 2)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨R, rho, pRad, pTan, u, hball, by simpa using hcent, hle⟩

/-- **Intended-domain non-vacuity for Theorem `\label{maintheostatic}` (Type B, `0 < γ ≤ β < 1`)**:
at `(G, K, κ, ν, γ, β, δc) = (1, 1, 1, -1/2, 1/2, 1/2, 1)`, `y_P = 5/9 < 64/81 = y_b`, so a
unique Type B static self-gravitating polytropic elastic ball exists with `p_rad ≤ p_tan` on
`[0, R]`. -/
theorem maintheostatic_typeB_posBeta_nonvacuous :
    ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType .typeB 1 1 1 (-1 / 2) (1 / 2) (1 / 2) 1 R rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = 1) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) := by
  have hadm : polyAdmissible (-1 / 2) (1 / 2) (1 / 2) := by
    rw [polyAdmissible_def]; norm_num
  have hyP_lt : (4 - 3 * (1 / 2 : ℝ)) / (3 * (2 - (1 / 2 : ℝ))) <
      (1 - ((1 / 2 : ℝ) / (3 * (1 / 2 : ℝ))) *
        ((1 + (-1 / 2 : ℝ)) / (1 - (-1 / 2 : ℝ)))) ^ (1 / (1 / 2 : ℝ)) := by
    have hbase : 1 - ((1 / 2 : ℝ) / (3 * (1 / 2 : ℝ))) *
        ((1 + (-1 / 2 : ℝ)) / (1 - (-1 / 2 : ℝ))) = 8 / 9 := by norm_num
    have hexp : (1 / (1 / 2 : ℝ)) = (2 : ℕ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast]
    norm_num
  obtain ⟨R, rho, pRad, pTan, u, hball, hcent, hle, _⟩ :=
    existsUnique_staticPolyBall_typeB (G := 1) (K := 1) (κ := 1) (δc := 1)
      (ν := -1 / 2) (γ := 1 / 2) (β := 1 / 2)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) hadm (Or.inl ⟨by norm_num, le_rfl, by norm_num⟩) hyP_lt
  exact ⟨R, rho, pRad, pTan, u, hball, by simpa using hcent, hle⟩

/-- **Intended-domain non-vacuity for Theorem `\label{maintheostatic}` (Type B, `β < γ ≤ 1`,
`β < 0`)**: at `(G, K, κ, ν, γ, β, δc) = (1, 1, 1, 0, 1, -1, 1)`, `y_P = 1/3 < 3/4 = y_b`, so a
unique Type B static self-gravitating polytropic elastic ball exists with `p_rad ≤ p_tan` on
`[0, R]`. -/
theorem maintheostatic_typeB_negBeta_nonvacuous :
    ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType .typeB 1 1 1 0 1 (-1) 1 R rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = 1) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 R, pRad t r ≤ pTan t r) := by
  have hadm : polyAdmissible 0 1 (-1) := by
    rw [polyAdmissible_def]; norm_num
  have hyP_lt : (4 - 3 * (1 : ℝ)) / (3 * (2 - (1 : ℝ))) <
      (1 - ((-1 : ℝ) / (3 * (1 : ℝ))) * ((1 + (0 : ℝ)) / (1 - (0 : ℝ)))) ^ (1 / (-1 : ℝ)) := by
    have hbase : 1 - ((-1 : ℝ) / (3 * (1 : ℝ))) * ((1 + (0 : ℝ)) / (1 - (0 : ℝ))) = 4 / 3 := by
      norm_num
    have hexp : (1 / (-1 : ℝ)) = (-1 : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_neg_one]
    norm_num
  obtain ⟨R, rho, pRad, pTan, u, hball, hcent, hle, _⟩ :=
    existsUnique_staticPolyBall_typeB (G := 1) (K := 1) (κ := 1) (δc := 1)
      (ν := 0) (γ := 1) (β := -1)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) hadm (Or.inr ⟨by norm_num, le_rfl⟩) hyP_lt
  exact ⟨R, rho, pRad, pTan, u, hball, by simpa using hcent, hle⟩

/-- **Zero-boundary-shear (`y_b = 0`) Type A non-vacuity witness** (`§4`, lines 1837–1840, 1889):
at `(G, K, κ, ν, γ, β, δc) = (1, 1, 1, 1/2, 3, 3, 1)` (a polytropic fluid ball on the curve
`β = 3 ((1 - ν) / (1 + ν)) γ` where `y_b = 0`), a finite-extinction Type A static self-gravitating
polytropic elastic ball (`R_max = R < ∞`, vanishing boundary density and zero boundary shear)
exists, confirming that `IsStaticPolyElasticBall` is non-vacuous on the zero-boundary-shear
curve included in Conjecture 1. -/
theorem zeroBoundaryShear_polytropicFluid_typeA_nonvacuous :
    polyBoundaryShear (1 / 2) 3 3 = 0 ∧
    ∃ (R : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsStaticPolyElasticBallOfType .typeA 1 1 1 (1 / 2) 3 3 1 R rho pRad pTan u := by
  have hadm : polyAdmissible (1 / 2) 3 3 := by rw [polyAdmissible_def]; norm_num
  have hyb0 : polyBoundaryShear (1 / 2) 3 3 = 0 :=
    (polyBoundaryShear_eq_zero_iff hadm).mpr (by norm_num)
  have hθ : 0 < polyTheta 1 1 1 (1 / 2) :=
    polyTheta_pos_of_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨R_max, _, δ, hmax, _⟩ := existsUnique_maximalPolyRadialSol (γ := 3) (β := 3)
    (θ := polyTheta 1 1 1 (1 / 2)) (α := 0) (by norm_num) zero_lt_one
  have hfin : R_max < ⊤ :=
    teoremone_partA (by norm_num) (by norm_num) le_rfl hθ zero_lt_one hmax
  cases R_max with
  | top => exact (lt_irrefl ⊤ hfin).elim
  | coe R₀ =>
    have hsol := hmax.1.1
    have hR₀ : 0 < R₀ := WithTop.coe_pos.mp hsol.1
    have hδ_zero : Tendsto δ (𝓝[<] R₀) (𝓝 0) :=
      (hmax.tendsto_zero_of_lt_top (by norm_num) hθ le_rfl).1
    have hel := isElasticConstitutive_poly zero_lt_one hadm
    have hmax_el : IsMaximalStaticElasticSol 1 1 (polyPRad 1 (1 / 2) 3 3)
        (polyPTan 1 (1 / 2) 3 3) 1 (R₀ : WithTop ℝ) δ :=
      (isMaximalStaticElasticSol_poly_iff zero_lt_one hadm).mpr hmax
    have hpRad_eq : ∀ r ∈ Set.Ico 0 R₀,
        (1 : ℝ) / 3 + polyPRad 1 (1 / 2) 3 3 (δ r) (avgDensityStatic δ r) =
          (1 / 3) * (δ r) ^ 3 := fun r hr ↦ by
      have hm : r ∈ staticInterval (R₀ : WithTop ℝ) := by rw [staticInterval_coe]; exact hr
      have hδp : 0 < δ r := hsol.2.2.2.1 r hm
      have hηp : 0 < avgDensityStatic δ r := hsol.avgDensityStatic_pos hm
      rw [polyPRad_fluidLimit 1 (by norm_num) hδp hηp, polytropicFluidPRad_def,
        polytropicFluidPressure_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hpTan_eq : ∀ r ∈ Set.Ico 0 R₀,
        (1 : ℝ) / 3 + polyPTan 1 (1 / 2) 3 3 (δ r) (avgDensityStatic δ r) =
          (1 / 3) * (δ r) ^ 3 := fun r hr ↦ by
      have hm : r ∈ staticInterval (R₀ : WithTop ℝ) := by rw [staticInterval_coe]; exact hr
      have hδp : 0 < δ r := hsol.2.2.2.1 r hm
      have hηp : 0 < avgDensityStatic δ r := hsol.avgDensityStatic_pos hm
      rw [polyPTan_fluidLimit 1 (by norm_num) hδp hηp, polytropicFluidPTan_def,
        polytropicFluidPressure_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hpRad_pos : ∀ r ∈ Set.Ico 0 R₀,
        0 < (1 : ℝ) / 3 + polyPRad 1 (1 / 2) 3 3 (δ r) (avgDensityStatic δ r) := fun r hr ↦ by
      rw [hpRad_eq r hr]
      have hm : r ∈ staticInterval (R₀ : WithTop ℝ) := by rw [staticInterval_coe]; exact hr
      exact mul_pos (by norm_num) (pow_pos (hsol.2.2.2.1 r hm) 3)
    have hpTan_pos : ∀ r ∈ Set.Ico 0 R₀,
        0 < (1 : ℝ) / 3 + polyPTan 1 (1 / 2) 3 3 (δ r) (avgDensityStatic δ r) := fun r hr ↦ by
      rw [hpTan_eq r hr]
      have hm : r ∈ staticInterval (R₀ : WithTop ℝ) := by rw [staticInterval_coe]; exact hr
      exact mul_pos (by norm_num) (pow_pos (hsol.2.2.2.1 r hm) 3)
    have hcube_zero : Tendsto (fun r ↦ (1 / 3 : ℝ) * (δ r) ^ 3) (𝓝[<] R₀) (𝓝 0) := by
      simpa using (hδ_zero.pow 3).const_mul (1 / 3 : ℝ)
    have hpRad_zero : Tendsto
        (fun r ↦ (1 : ℝ) / 3 + polyPRad 1 (1 / 2) 3 3 (δ r) (avgDensityStatic δ r))
        (𝓝[<] R₀) (𝓝 0) :=
      hcube_zero.congr' (eventually_of_mem (Ioo_mem_nhdsLT hR₀) fun r hr ↦
        (hpRad_eq r ⟨hr.1.le, hr.2⟩).symm)
    have hpTan_zero : Tendsto
        (fun r ↦ (1 : ℝ) / 3 + polyPTan 1 (1 / 2) 3 3 (δ r) (avgDensityStatic δ r))
        (𝓝[<] R₀) (𝓝 0) :=
      hcube_zero.congr' (eventually_of_mem (Ioo_mem_nhdsLT hR₀) fun r hr ↦
        (hpTan_eq r ⟨hr.1.le, hr.2⟩).symm)
    exact ⟨hyb0, R₀, staticExtinctRho 1 R₀ δ,
      staticExtinctPRad (1 / 3) R₀ (polyPRad 1 (1 / 2) 3 3) δ,
      staticExtinctPTan (1 / 3) R₀ (polyPTan 1 (1 / 2) 3 3) δ, staticTruncU,
      isStaticElasticBallOfType_of_extinction hel zero_lt_one (by norm_num) hmax_el hR₀
        hpRad_pos hpTan_pos hδ_zero hpRad_zero hpTan_zero⟩

end NonVacuity

end Papers.arxiv_2104_11126
