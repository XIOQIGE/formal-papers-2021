module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_15920.AtmosFluxDefs

/-!
# Atmospheric Euler Entropy-Conservative Flux and Gauge Invariance (`arXiv:2110.15920v2`)

Fluctuation realization, consistency, conservative entropy shuffle, left-slot Hadamard gauge
invariance, periodic multi-element 3D semi-discrete entropy conservation under gravity and Coriolis
rotation, and non-vacuity witnesses for the Chandrashekar–Renac atmospheric Euler numerical flux
from Section 4.6 of Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, ll. 1752–1889).

## Main declarations

- `Papers.arxiv_2110_15920`: `atmosPressureStar_pos`, `atmosRhoHat_pos`,
  `atmosEulerLeftFlux_eq_primitive`, `fluctuationFlux_atmos_eq`,
  `isConsistentFluctMatrix_atmosFluctA`, `isConsistentFluctFlux_atmosFluctH`,
  `isConsistentFluctuation_atmosECFlux`, `isConservativeShuffle_atmosECFlux`,
  `hadamard_colConst_mulVec_one`, `leftSlot_first_deriv_eq_zero`,
  `leftSlot_dg_first_deriv_eq_zero`, `leftSlot_dg_second_deriv_eq_surface`,
  `fluctDGRHS_atmosECFlux_eq_core`, `fluctDGRHS_atmosECFlux_surf_eq_core`,
  `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_ec`, `witness_atmosECFlux_nonvacuity`.

## Source correspondence (`blesdg.tex`, ll. 1752–1889)

- Sec. 4.6 (Eqs. (73a–d), (74a–b), (75a–b), (76), ll. 1759–1833): `atmosPressureStar_pos`,
  `atmosRhoHat_pos`, `atmosEulerLeftFlux_eq_primitive`, `fluctuationFlux_atmos_eq`,
  `isConsistentFluctMatrix_atmosFluctA`, `isConsistentFluctFlux_atmosFluctH`,
  `isConsistentFluctuation_atmosECFlux`, `isConservativeShuffle_atmosECFlux`,
  `hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_ec`, `witness_atmosECFlux_nonvacuity`.
- Sec. 4.6 left-slot gauge invariance (Eqs. (77)–(78), ll. 1834–1888):
  `hadamard_colConst_mulVec_one`, `leftSlot_first_deriv_eq_zero`,
  `leftSlot_dg_first_deriv_eq_zero`, `leftSlot_dg_second_deriv_eq_surface`,
  `fluctDGRHS_atmosECFlux_eq_core`, `fluctDGRHS_atmosECFlux_surf_eq_core`.
-/

public section

namespace Papers.arxiv_2110_15920

open Set NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### 1. Positivity and Fluctuation Realization -/

section PositivityAndRealization

/-- Positivity of two-point interface pressure `p*` on admissible state-position pairs for
`1 < γ`. -/
theorem atmosPressureStar_pos {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {qMinus qPlus : Fin 5 → ℝ} {xMinus xPlus : Fin 3 → ℝ}
    (hqMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    (hqPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) :
    0 < atmosPressureStar γ φ qMinus xMinus qPlus xPlus := by
  rw [mem_atmosStatePosAdmissibleSet_iff] at hqMinus hqPlus; rw [atmosPressureStar_def]
  exact div_pos (twoPointAvg_pos (mem_atmosAdmissibleSet_iff.mp hqMinus).1
      (mem_atmosAdmissibleSet_iff.mp hqPlus).1)
    (mul_pos two_pos (twoPointAvg_pos (atmosInvTemp_pos hγ hqMinus) (atmosInvTemp_pos hγ hqPlus)))

/-- Positivity of the nonsymmetric two-point density factor `ρ̂` on admissible state-position pairs
for `1 < γ`. -/
theorem atmosRhoHat_pos {γ : ℝ} (hγ : 1 < γ) {φ : (Fin 3 → ℝ) → ℝ}
    {qMinus qPlus : Fin 5 → ℝ} {xMinus xPlus : Fin 3 → ℝ}
    (hqMinus : (qMinus, xMinus) ∈ atmosStatePosAdmissibleSet φ)
    (hqPlus : (qPlus, xPlus) ∈ atmosStatePosAdmissibleSet φ) :
    0 < atmosRhoHat γ φ qMinus xMinus qPlus xPlus := by
  rw [mem_atmosStatePosAdmissibleSet_iff] at hqMinus hqPlus
  have hbM := atmosInvTemp_pos hγ hqMinus; rw [atmosRhoHat_def]
  exact div_pos (mul_pos (twoPointAvg_pos hbM (atmosInvTemp_pos hγ hqPlus))
    (Real.logarithmicMean_pos (mem_atmosAdmissibleSet_iff.mp hqMinus).1
      (mem_atmosAdmissibleSet_iff.mp hqPlus).1)) hbM

/-- Primitive-variable 5-component representation of the subtracted left-slot Euler flux when
`qMinus 0 ≠ 0`. -/
theorem atmosEulerLeftFlux_eq_primitive (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3)
    {qMinus : Fin 5 → ℝ} (hρ : qMinus 0 ≠ 0) (xMinus : Fin 3 → ℝ) :
    atmosEulerLeftFlux γ φ k qMinus xMinus =
      ![qMinus 0 * atmosVelocity qMinus k,
        qMinus 0 * atmosVelocity qMinus k * atmosVelocity qMinus 0 +
          (if k = 0 then atmosPressure γ (φ xMinus) qMinus else 0),
        qMinus 0 * atmosVelocity qMinus k * atmosVelocity qMinus 1 +
          (if k = 1 then atmosPressure γ (φ xMinus) qMinus else 0),
        qMinus 0 * atmosVelocity qMinus k * atmosVelocity qMinus 2 +
          (if k = 2 then atmosPressure γ (φ xMinus) qMinus else 0),
        qMinus 4 * atmosVelocity qMinus k +
          atmosVelocity qMinus k * atmosPressure γ (φ xMinus) qMinus] := by
  refine fin5_ext ?_ (fun i ↦ ?_) ?_
  · simp only [atmosEulerLeftFlux_apply, Fin.castSucc_zero, atmosH_zero, Matrix.cons_val_zero,
      atmosVelocity_apply]; exact (mul_div_cancel₀ _ hρ).symm
  · have hm : qMinus (momIdx i) = qMinus 0 * atmosVelocity qMinus i := by
      rw [atmosVelocity_apply, mul_div_cancel₀ _ hρ]
    rw [atmosEulerLeftFlux_apply, atmosH_momIdx, hm]; fin_cases i <;> fin_cases k <;> simp <;> ring
  · simp only [atmosEulerLeftFlux_apply, show (4 : Fin 5).castSucc = (4 : Fin 6) by rfl,
      atmosH_four, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Unconditional algebraic identity realizing `atmosECFlux` as the Castro–Renac fluctuation flux
associated with `(atmosH γ φ k, atmosFluctA γ φ k, atmosFluctH γ φ k)`. -/
theorem fluctuationFlux_atmos_eq (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3)
    (qMinus : Fin 5 → ℝ) (xMinus : Fin 3 → ℝ) (qPlus : Fin 5 → ℝ) (xPlus : Fin 3 → ℝ) :
    fluctuationFlux (atmosH γ φ k) (atmosFluctA γ φ k) (atmosFluctH γ φ k)
        qMinus xMinus qPlus xPlus = atmosECFlux γ φ k qMinus xMinus qPlus xPlus := by
  rw [fluctuationFlux_eq_mulVec_sub]; refine fin5_ext ?_ (fun i ↦ ?_) ?_
  · simp only [Pi.add_apply, atmosFluctA_mulVec_zero, Pi.sub_apply, atmosFluctH_zero,
      atmosMassFluxStar_comm qPlus qMinus, atmosECFlux_apply, atmosECCoreFlux_zero,
      atmosEulerLeftFlux_apply, Fin.castSucc_zero]; ring
  · simp only [Pi.add_apply, atmosFluctA_mulVec_momIdx, Pi.sub_apply, atmosFluctH_momIdx,
      atmosFluctH_five, atmosH_five, sub_self, mul_zero, atmosMassFluxStar_comm qPlus qMinus,
      twoPointAvg_comm (atmosVelocity qPlus i), atmosPressureStar_comm γ φ qPlus xPlus,
      atmosECFlux_apply, atmosECCoreFlux_momIdx, atmosEulerLeftFlux_apply, twoPointJump_def]
    by_cases hik : i = k <;> simp [hik] <;> ring
  · simp only [Pi.add_apply, atmosFluctA_mulVec_four, Pi.sub_apply, atmosFluctH_four,
      atmosEnergyStar_comm γ φ qPlus xPlus, atmosMassFluxStar_comm qPlus qMinus,
      twoPointAvg_comm (atmosVelocity qPlus k), atmosPressureStar_comm γ φ qPlus xPlus,
      atmosECFlux_apply, atmosECCoreFlux_four, atmosEulerLeftFlux_apply,
      show (4 : Fin 5).castSucc = (4 : Fin 6) by rfl]; ring

end PositivityAndRealization

/-! ### 2. Consistency of Atmospheric Fluctuation Components -/

section Consistency

private lemma atmosMassFluxStar_self {q : Fin 5 → ℝ} (hρ : 0 < q 0) (i : Fin 3) :
    atmosMassFluxStar q q i = q (momIdx i) := by
  rw [atmosMassFluxStar_def, Real.logarithmicMean_self hρ.le, twoPointAvg_self,
    atmosVelocity_apply, mul_div_cancel₀ _ hρ.ne']

private lemma atmosPressureStar_self {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    atmosPressureStar γ φ q x q x = atmosPressure γ (φ x) q := by
  have hρ := (mem_atmosAdmissibleSet_iff.mp hq).1; have hp := atmosPressure_pos hγ hq
  rw [atmosPressureStar_def, twoPointAvg_self, twoPointAvg_self, atmosInvTemp_def]
  field_simp [hρ.ne', hp.ne']

private lemma atmosEnergyStar_self {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    atmosEnergyStar γ φ q x q x = q 4 / q 0 := by
  have hρ := (mem_atmosAdmissibleSet_iff.mp hq).1; have hp := atmosPressure_pos hγ hq
  have hb := atmosInvTemp_pos hγ hq; have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [atmosEnergyStar_def, Real.logarithmicMean_self hb.le, twoPointAvg_self,
    atmosVelAvgNormSq_def, atmosVelNormSqAvg_def, twoPointAvg_self]
  simp only [twoPointAvg_self, atmosInvTemp_def]
  have h1 : 1 / (2 * (γ - 1) * (q 0 / (2 * atmosPressure γ (φ x) q))) =
      atmosPressure γ (φ x) q / ((γ - 1) * q 0) := by field_simp [hγ1, hρ.ne', hp.ne']
  rw [h1, atmosPressure_eq_primitive hρ.ne', atmosTotalEnergy_def, atmosDensity_def,
    ← Finset.mul_sum]; field_simp [hγ1, hρ.ne']; ring

private lemma atmosRhoHat_self {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    {q : Fin 5 → ℝ} {x : Fin 3 → ℝ} (hq : q ∈ atmosAdmissibleSet (φ x)) :
    atmosRhoHat γ φ q x q x = q 0 := by
  rw [atmosRhoHat_def, twoPointAvg_self,
    Real.logarithmicMean_self (mem_atmosAdmissibleSet_iff.mp hq).1.le,
    mul_div_cancel_left₀ _ (atmosInvTemp_pos hγ hq).ne']

/-- Matrix consistency `2 𝒜_k(q, x, q, x) = A_k(q, x)` of `atmosFluctA` on admissible states for
`1 < γ`. -/
theorem isConsistentFluctMatrix_atmosFluctA {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (k : Fin 3) :
    IsConsistentFluctMatrix (atmosStatePosAdmissibleSet φ) (atmosA k) (atmosFluctA γ φ k) := by
  intro q x hqx; rw [mem_atmosStatePosAdmissibleSet_iff] at hqx; ext r c
  simp only [Matrix.smul_apply, smul_eq_mul, atmosFluctA_apply, atmosA_apply,
    atmosRhoHat_self hγ φ hqx]; ring

/-- Vector flux consistency `ℋ_k(q, x, q, x) = h_k(q, x)` of `atmosFluctH` on admissible states
for `1 < γ`. -/
theorem isConsistentFluctFlux_atmosFluctH {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (k : Fin 3) :
    IsConsistentFluctFlux (atmosStatePosAdmissibleSet φ) (atmosH γ φ k) (atmosFluctH γ φ k) := by
  intro q x hqx; rw [mem_atmosStatePosAdmissibleSet_iff] at hqx
  have hρ := (mem_atmosAdmissibleSet_iff.mp hqx).1
  refine fin6_ext ?_ (fun i ↦ ?_) ?_ (by rw [atmosFluctH_five, atmosH_five])
  · rw [atmosFluctH_zero, atmosH_zero, atmosMassFluxStar_self hρ]
  · rw [atmosFluctH_momIdx, atmosH_momIdx, atmosMassFluxStar_self hρ, twoPointAvg_self,
      atmosPressureStar_self hγ φ hqx, atmosVelocity_apply, atmosVelocity_apply]
    by_cases hik : i = k <;> simp [hik]; ring
  · rw [atmosFluctH_four, atmosH_four, atmosEnergyStar_self hγ φ hqx,
      atmosMassFluxStar_self hρ, twoPointAvg_self, atmosPressureStar_self hγ φ hqx,
      atmosVelocity_apply]; field_simp [hρ.ne']

/-- Fluctuation consistency `𝒟_k(q, x, q, x) = 0` of `atmosECFlux` on admissible states for
`1 < γ`. -/
theorem isConsistentFluctuation_atmosECFlux {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (k : Fin 3) :
    IsConsistentFluctuation (atmosStatePosAdmissibleSet φ) (atmosECFlux γ φ k) := by
  intro q x hqx; rw [← fluctuationFlux_atmos_eq]
  exact isConsistentFluctuation_fluctuationFlux (atmosFluctA γ φ k)
    (isConsistentFluctFlux_atmosFluctH hγ φ k) q x hqx

end Consistency

/-! ### 3. Conservative Entropy Shuffle for Atmospheric Euler -/

section ConservativeShuffle

private lemma atmosEntropyVars_dot_atmosEulerLeftFlux {γ : ℝ} (hγ : 1 < γ)
    (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) {q : Fin 5 → ℝ} {x : Fin 3 → ℝ}
    (hq : q ∈ atmosAdmissibleSet (φ x)) :
    atmosEntropyVars γ φ q x ⬝ᵥ atmosEulerLeftFlux γ φ k q x =
      q 0 * atmosVelocity q k + atmosEntropyFlux γ φ k q x := by
  have hρ := (mem_atmosAdmissibleSet_iff.mp hq).1; have hp := atmosPressure_pos hγ hq
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hq4 : q 4 = atmosPressure γ (φ x) q / (γ - 1) + q 0 * φ x +
      2⁻¹ * q 0 * ∑ j : Fin 3, atmosVelocity q j ^ 2 := by
    have hp_prim := atmosPressure_eq_primitive (γ := γ) (φx := φ x) hρ.ne'
    rw [atmosTotalEnergy_def, atmosDensity_def, ← Finset.mul_sum] at hp_prim
    have hdiv := congr_arg (fun z ↦ z / (γ - 1)) hp_prim
    rw [mul_div_cancel_left₀ _ hγ1] at hdiv; linarith
  have hmom (i : Fin 3) : q (momIdx i) = q 0 * atmosVelocity q i := by
    rw [atmosVelocity_apply, mul_div_cancel₀ _ hρ.ne']
  rw [dotProduct_fin5]
  simp only [atmosEulerLeftFlux_apply, Fin.castSucc_zero, atmosH_zero, atmosH_momIdx,
    show (4 : Fin 5).castSucc = (4 : Fin 6) by rfl, atmosH_four, atmosEntropyVars_zero,
    atmosEntropyVars_momIdx, atmosEntropyVars_four, atmosEntropyFlux_def, atmosEntropy_def]
  have hsum_mom : (∑ i : Fin 3, 2 * atmosInvTemp γ (φ x) q * atmosVelocity q i *
        (q (momIdx i) * atmosVelocity q k + if i = k then atmosPressure γ (φ x) q else 0)) =
      2 * atmosInvTemp γ (φ x) q * q 0 * atmosVelocity q k * (∑ i : Fin 3, atmosVelocity q i ^ 2) +
      2 * atmosInvTemp γ (φ x) q * atmosVelocity q k * atmosPressure γ (φ x) q := by
    simp_rw [hmom, mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_mom, hmom k, hq4, atmosInvTemp_def]; field_simp [hγ1, hp.ne']; ring

private lemma atmos_geo_jump_contraction {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (k : Fin 3) {qMinus qPlus : Fin 5 → ℝ} {xMinus xPlus : Fin 3 → ℝ}
    (hqMinus : qMinus ∈ atmosAdmissibleSet (φ xMinus))
    (hqPlus : qPlus ∈ atmosAdmissibleSet (φ xPlus)) :
    (2 * atmosInvTemp γ (φ xMinus) qMinus * atmosVelocity qMinus k) *
        (2⁻¹ * atmosRhoHat γ φ qMinus xMinus qPlus xPlus * twoPointJump (φ xMinus) (φ xPlus)) -
      (2 * atmosInvTemp γ (φ xPlus) qPlus * atmosVelocity qPlus k) *
        (2⁻¹ * atmosRhoHat γ φ qPlus xPlus qMinus xMinus * twoPointJump (φ xPlus) (φ xMinus)) =
      2 * atmosMassFluxStar qMinus qPlus k *
        twoPointAvg (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus) *
        twoPointJump (φ xMinus) (φ xPlus) := by
  have hbM := (atmosInvTemp_pos hγ hqMinus).ne'; have hbP := (atmosInvTemp_pos hγ hqPlus).ne'
  rw [atmosRhoHat_def, atmosRhoHat_def, Real.logarithmicMean_comm (qPlus 0) (qMinus 0),
    twoPointAvg_comm (atmosInvTemp γ (φ xPlus) qPlus), twoPointJump_swap (φ xMinus) (φ xPlus),
    atmosMassFluxStar_def, twoPointAvg_def (atmosVelocity qMinus k) (atmosVelocity qPlus k)]
  field_simp [hbM, hbP]; ring

private lemma atmosSpecificEntropy_eq_log_invTemp {γ φx : ℝ} (hγ : 1 < γ) {q : Fin 5 → ℝ}
    (hq : q ∈ atmosAdmissibleSet φx) :
    atmosSpecificEntropy γ φx q =
      (1 - γ) * Real.log (q 0) - Real.log 2 - Real.log (atmosInvTemp γ φx q) := by
  have hρ := (mem_atmosAdmissibleSet_iff.mp hq).1; have hp := atmosPressure_pos hγ hq
  have hb := atmosInvTemp_pos hγ hq
  have hp_eq : atmosPressure γ φx q = q 0 / (2 * atmosInvTemp γ φx q) := by
    rw [atmosInvTemp_def]; field_simp [hρ.ne', hp.ne']
  rw [atmosSpecificEntropy_def, Real.log_div hp.ne' (Real.rpow_pos_of_pos hρ γ).ne',
    Real.log_rpow hρ, hp_eq, Real.log_div hρ.ne' (mul_pos two_pos hb).ne',
    Real.log_mul two_pos.ne' hb.ne']; ring

private lemma neg_twoPointJump_specificEntropy_div {γ : ℝ} (hγ : 1 < γ)
    (φ : (Fin 3 → ℝ) → ℝ) {qMinus qPlus : Fin 5 → ℝ} {xMinus xPlus : Fin 3 → ℝ}
    (hqMinus : qMinus ∈ atmosAdmissibleSet (φ xMinus))
    (hqPlus : qPlus ∈ atmosAdmissibleSet (φ xPlus)) :
    -twoPointJump (atmosSpecificEntropy γ (φ xMinus) qMinus)
        (atmosSpecificEntropy γ (φ xPlus) qPlus) / (γ - 1) =
      twoPointJump (qMinus 0) (qPlus 0) / Real.logarithmicMean (qMinus 0) (qPlus 0) +
        twoPointJump (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus) /
          ((γ - 1) * Real.logarithmicMean (atmosInvTemp γ (φ xMinus) qMinus)
            (atmosInvTemp γ (φ xPlus) qPlus)) := by
  have hρM := (mem_atmosAdmissibleSet_iff.mp hqMinus).1
  have hρP := (mem_atmosAdmissibleSet_iff.mp hqPlus).1
  have hbM := atmosInvTemp_pos hγ hqMinus; have hbP := atmosInvTemp_pos hγ hqPlus
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρLog_ne := (Real.logarithmicMean_pos hρM hρP).ne'
  have hbLog_ne := (Real.logarithmicMean_pos hbM hbP).ne'
  have hlogρ : twoPointJump (Real.log (qMinus 0)) (Real.log (qPlus 0)) =
      twoPointJump (qMinus 0) (qPlus 0) / Real.logarithmicMean (qMinus 0) (qPlus 0) := by
    rw [eq_div_iff hρLog_ne, mul_comm]; exact logarithmicMean_mul_twoPointJump_log hρM hρP
  have hlogb : twoPointJump (Real.log (atmosInvTemp γ (φ xMinus) qMinus))
        (Real.log (atmosInvTemp γ (φ xPlus) qPlus)) =
      twoPointJump (atmosInvTemp γ (φ xMinus) qMinus) (atmosInvTemp γ (φ xPlus) qPlus) /
        Real.logarithmicMean (atmosInvTemp γ (φ xMinus) qMinus)
          (atmosInvTemp γ (φ xPlus) qPlus) := by
    rw [eq_div_iff hbLog_ne, mul_comm]; exact logarithmicMean_mul_twoPointJump_log hbM hbP
  have hs_jump : -twoPointJump (atmosSpecificEntropy γ (φ xMinus) qMinus)
        (atmosSpecificEntropy γ (φ xPlus) qPlus) =
      (γ - 1) * twoPointJump (Real.log (qMinus 0)) (Real.log (qPlus 0)) +
        twoPointJump (Real.log (atmosInvTemp γ (φ xMinus) qMinus))
          (Real.log (atmosInvTemp γ (φ xPlus) qPlus)) := by
    rw [twoPointJump_def, atmosSpecificEntropy_eq_log_invTemp hγ hqMinus,
      atmosSpecificEntropy_eq_log_invTemp hγ hqPlus, twoPointJump_def, twoPointJump_def]; ring
  rw [hs_jump, hlogρ, hlogb]; field_simp [hγ1, hρLog_ne, hbLog_ne]

private lemma atmos_core_shuffle_contraction {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (k : Fin 3) {qMinus qPlus : Fin 5 → ℝ} {xMinus xPlus : Fin 3 → ℝ}
    (hqMinus : qMinus ∈ atmosAdmissibleSet (φ xMinus))
    (hqPlus : qPlus ∈ atmosAdmissibleSet (φ xPlus)) :
    atmosEntropyVars γ φ qMinus xMinus ⬝ᵥ atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus -
        atmosEntropyVars γ φ qPlus xPlus ⬝ᵥ atmosECCoreFlux γ φ k qPlus xPlus qMinus xMinus =
      -twoPointJump (qMinus 0 * atmosVelocity qMinus k) (qPlus 0 * atmosVelocity qPlus k) := by
  have hρLog_ne := (Real.logarithmicMean_pos (mem_atmosAdmissibleSet_iff.mp hqMinus).1
    (mem_atmosAdmissibleSet_iff.mp hqPlus).1).ne'
  have hbAvg_ne := (twoPointAvg_pos (atmosInvTemp_pos hγ hqMinus) (atmosInvTemp_pos hγ hqPlus)).ne'
  have hgeo := atmos_geo_jump_contraction hγ φ k hqMinus hqPlus
  have hns := neg_twoPointJump_specificEntropy_div hγ φ hqMinus hqPlus
  set bM := atmosInvTemp γ (φ xMinus) qMinus with hbM_def
  set bP := atmosInvTemp γ (φ xPlus) qPlus with hbP_def
  set uM := atmosVelocity qMinus with huM_def
  set uP := atmosVelocity qPlus with huP_def
  set βM := atmosEntropyVars γ φ qMinus xMinus with hβM_def
  set βP := atmosEntropyVars γ φ qPlus xPlus with hβP_def
  set mStar := atmosMassFluxStar qMinus qPlus k with hmStar_def
  set pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus with hpStar_def
  set eStar := atmosEnergyStar γ φ qMinus xMinus qPlus xPlus with heStar_def
  have hdecomp : βM ⬝ᵥ atmosECCoreFlux γ φ k qMinus xMinus qPlus xPlus -
        βP ⬝ᵥ atmosECCoreFlux γ φ k qPlus xPlus qMinus xMinus =
      -((βP 0 - βM 0) * mStar +
          (∑ i : Fin 3, (βP (momIdx i) - βM (momIdx i)) * mStar * twoPointAvg (uM i) (uP i)) +
          (βP (momIdx k) - βM (momIdx k)) * pStar +
          (βP 4 - βM 4) * (eStar * mStar + twoPointAvg (uM k) (uP k) * pStar)) +
        ((2 * bM * uM k) *
            (2⁻¹ * atmosRhoHat γ φ qMinus xMinus qPlus xPlus * twoPointJump (φ xMinus) (φ xPlus)) -
          (2 * bP * uP k) * (2⁻¹ * atmosRhoHat γ φ qPlus xPlus qMinus xMinus *
            twoPointJump (φ xPlus) (φ xMinus))) := by
    have hsplit (β : Fin 5 → ℝ) (geo : ℝ) :
        (∑ i : Fin 3, β (momIdx i) *
            (mStar * twoPointAvg (uM i) (uP i) + if i = k then pStar + geo else 0)) =
          (∑ i : Fin 3, β (momIdx i) * mStar * twoPointAvg (uM i) (uP i)) +
            β (momIdx k) * pStar + β (momIdx k) * geo := by
      have hterm (i : Fin 3) : β (momIdx i) *
            (mStar * twoPointAvg (uM i) (uP i) + if i = k then pStar + geo else 0) =
          β (momIdx i) * mStar * twoPointAvg (uM i) (uP i) +
            (if i = k then β (momIdx i) * pStar else 0) +
            (if i = k then β (momIdx i) * geo else 0) := by
        by_cases hik : i = k <;> simp [hik] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [dotProduct_fin5, dotProduct_fin5]
    simp only [atmosECCoreFlux_zero, atmosECCoreFlux_momIdx, atmosECCoreFlux_four,
      ← huM_def, ← huP_def]
    simp_rw [atmosMassFluxStar_comm qMinus qPlus, atmosPressureStar_comm γ φ qMinus xMinus,
      atmosEnergyStar_comm γ φ qMinus xMinus, twoPointAvg_comm (uP _), ← hmStar_def,
      ← hpStar_def, ← heStar_def]
    rw [hsplit βM, hsplit βP, hβM_def, hβP_def, atmosEntropyVars_momIdx, atmosEntropyVars_momIdx,
      ← hbM_def, ← hbP_def, ← huM_def, ← huP_def, ← hβM_def, ← hβP_def,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hβ0 : βP 0 - βM 0 =
      twoPointJump (qMinus 0) (qPlus 0) / Real.logarithmicMean (qMinus 0) (qPlus 0) +
        twoPointJump bM bP / ((γ - 1) * Real.logarithmicMean bM bP) -
        atmosVelNormSqAvg qMinus qPlus * twoPointJump bM bP -
        2 * twoPointAvg bM bP *
          (∑ i : Fin 3, twoPointAvg (uM i) (uP i) * twoPointJump (uM i) (uP i)) +
        2 * twoPointAvg (φ xMinus) (φ xPlus) * twoPointJump bM bP +
        2 * twoPointAvg bM bP * twoPointJump (φ xMinus) (φ xPlus) := by
    have hs : (γ - atmosSpecificEntropy γ (φ xPlus) qPlus) / (γ - 1) -
          (γ - atmosSpecificEntropy γ (φ xMinus) qMinus) / (γ - 1) =
        -twoPointJump (atmosSpecificEntropy γ (φ xMinus) qMinus)
          (atmosSpecificEntropy γ (φ xPlus) qPlus) / (γ - 1) := by rw [twoPointJump_def]; ring
    have hkin : (∑ i : Fin 3, uP i ^ 2) * bP - (∑ i : Fin 3, uM i ^ 2) * bM =
        atmosVelNormSqAvg qMinus qPlus * twoPointJump bM bP + 2 * twoPointAvg bM bP *
          ∑ i : Fin 3, twoPointAvg (uM i) (uP i) * twoPointJump (uM i) (uP i) := by
      rw [← twoPointJump_def, twoPointJump_mul, huM_def, huP_def, ← atmosVelNormSqAvg_def]
      have hsq : twoPointJump (∑ i : Fin 3, uM i ^ 2) (∑ i : Fin 3, uP i ^ 2) =
          2 * ∑ i : Fin 3, twoPointAvg (uM i) (uP i) * twoPointJump (uM i) (uP i) := by
        simp only [twoPointJump_def, Fin.sum_univ_three, twoPointAvg_def]; ring
      rw [← huM_def, ← huP_def, hsq]; ring
    have hphi : 2 * φ xPlus * bP - 2 * φ xMinus * bM =
        2 * twoPointAvg (φ xMinus) (φ xPlus) * twoPointJump bM bP +
          2 * twoPointAvg bM bP * twoPointJump (φ xMinus) (φ xPlus) := by
      have hm := twoPointJump_mul (φ xMinus) (φ xPlus) bM bP; rw [twoPointJump_def] at hm; linarith
    rw [hβP_def, hβM_def, atmosEntropyVars_zero, atmosEntropyVars_zero, ← hbM_def, ← hbP_def,
      ← huM_def, ← huP_def]; linarith
  have hβm (i : Fin 3) : βP (momIdx i) - βM (momIdx i) =
      2 * (twoPointAvg bM bP * twoPointJump (uM i) (uP i) +
        twoPointAvg (uM i) (uP i) * twoPointJump bM bP) := by
    rw [hβP_def, hβM_def, atmosEntropyVars_momIdx, atmosEntropyVars_momIdx, ← hbM_def, ← hbP_def,
      ← huM_def, ← huP_def]
    have hm := twoPointJump_mul bM bP (uM i) (uP i); rw [twoPointJump_def] at hm; linarith
  have hβ4 : βP 4 - βM 4 = -2 * twoPointJump bM bP := by
    rw [hβP_def, hβM_def, atmosEntropyVars_four, atmosEntropyVars_four, ← hbM_def, ← hbP_def,
      twoPointJump_def]; ring
  have hpStar_mul : 2 * twoPointAvg bM bP * pStar = twoPointAvg (qMinus 0) (qPlus 0) := by
    rw [hpStar_def, atmosPressureStar_def, ← hbM_def, ← hbP_def]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hbAvg_ne)
  have hmStar_ρ : twoPointJump (qMinus 0) (qPlus 0) /
      Real.logarithmicMean (qMinus 0) (qPlus 0) * mStar =
      twoPointJump (qMinus 0) (qPlus 0) * twoPointAvg (uM k) (uP k) := by
    rw [hmStar_def, atmosMassFluxStar_def, ← huM_def, ← huP_def]; field_simp [hρLog_ne]
  have hsym_eq : (βP 0 - βM 0) * mStar +
        (∑ i : Fin 3, (βP (momIdx i) - βM (momIdx i)) * mStar * twoPointAvg (uM i) (uP i)) +
        (βP (momIdx k) - βM (momIdx k)) * pStar +
        (βP 4 - βM 4) * (eStar * mStar + twoPointAvg (uM k) (uP k) * pStar) =
      twoPointJump (qMinus 0 * uM k) (qPlus 0 * uP k) +
        2 * mStar * twoPointAvg bM bP * twoPointJump (φ xMinus) (φ xPlus) := by
    rw [hβ0, hβm k, hβ4]; simp_rw [hβm]
    rw [heStar_def, atmosEnergyStar_def, atmosVelAvgNormSq_def, ← hbM_def, ← hbP_def, ← huM_def,
      ← huP_def, show 1 / (2 * (γ - 1) * Real.logarithmicMean bM bP) =
        (2⁻¹ : ℝ) * (1 / ((γ - 1) * Real.logarithmicMean bM bP)) by
          rw [one_div, one_div, mul_assoc (2 : ℝ), mul_inv_rev, mul_comm],
      twoPointJump_mul (qMinus 0) (qPlus 0) (uM k) (uP k)]
    simp only [Fin.sum_univ_three]
    linear_combination hmStar_ρ + twoPointJump (uM k) (uP k) * hpStar_mul
  rw [hdecomp, hsym_eq]; linarith

/-- **Conservative Entropy Shuffle for Atmospheric Euler**: for `1 < γ` and every spatial
direction `k : Fin 3`, `atmosECFlux γ φ k` satisfies `IsConservativeShuffle` on
`atmosStatePosAdmissibleSet φ` with respect to `atmosEntropyVars γ φ` and
`atmosEntropyFlux γ φ k`. -/
theorem isConservativeShuffle_atmosECFlux {γ : ℝ} (hγ : 1 < γ) (φ : (Fin 3 → ℝ) → ℝ)
    (k : Fin 3) :
    IsConservativeShuffle (atmosStatePosAdmissibleSet φ) (atmosEntropyVars γ φ)
      (atmosEntropyFlux γ φ k) (atmosECFlux γ φ k) := by
  intro qMinus xMinus qPlus xPlus hqMinus hqPlus
  rw [mem_atmosStatePosAdmissibleSet_iff] at hqMinus hqPlus
  rw [atmosECFlux_def, atmosECFlux_def, dotProduct_sub, dotProduct_sub]
  have hcore := atmos_core_shuffle_contraction hγ φ k hqMinus hqPlus; rw [twoPointJump_def] at hcore
  linarith [hcore, atmosEntropyVars_dot_atmosEulerLeftFlux hγ φ k hqMinus,
    atmosEntropyVars_dot_atmosEulerLeftFlux hγ φ k hqPlus]

end ConservativeShuffle

/-! ### 4. Left-Slot Hadamard Gauge Invariance -/

section GaugeInvariance

/-- For any column-constant matrix `vecMulVec a 1` and arbitrary matrix `B`, the Hadamard row-sum
`((vecMulVec a 1) ⊙ B) *ᵥ 1` equals `fun i ↦ a i * (B *ᵥ 1) i`. -/
theorem hadamard_colConst_mulVec_one {n : Type*} [Fintype n] (a : n → ℝ) (B : Matrix n n ℝ) :
    ((Matrix.vecMulVec a (fun _ : n ↦ (1 : ℝ))) ⊙ B) *ᵥ (fun _ : n ↦ (1 : ℝ)) =
      fun i ↦ a i * (B *ᵥ fun _ ↦ 1) i := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    mul_one, ← Finset.mul_sum]

/-- Vanishing of the first Hadamard derivative sum for a column-constant left-slot matrix whenever
each `Q k` is exact for constants. -/
theorem leftSlot_first_deriv_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    {Q : Fin d → Matrix n n ℝ} (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (G : Fin d → Fin d → n → ℝ) (d0 : n → ℝ) :
    ∑ j : Fin d, ∑ k : Fin d,
      Matrix.diagonal (G j k) *ᵥ (((Matrix.vecMulVec d0 (fun _ ↦ 1)) ⊙ Q k) *ᵥ fun _ ↦ 1) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hadamard_colConst_mulVec_one, (hQ k).mulVec_one]; ext i; simp [Matrix.mulVec_diagonal]

/-- Modal-projected first Hadamard derivative vanishing for direction-indexed left-slot vectors
`d0 j` when each `Q k` is exact for constants. -/
theorem leftSlot_dg_first_deriv_eq_zero {n p : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (V : Matrix n p ℝ) {Q : Fin d → Matrix n n ℝ}
    (hQ : ∀ k : Fin d, IsExactForConstants (Q k)) (G : Fin d → Fin d → n → ℝ)
    (d0 : Fin d → n → ℝ) :
    Vᵀ *ᵥ ∑ j : Fin d, ∑ k : Fin d,
      (Matrix.diagonal (G j k) * (Q k ⊙ Matrix.vecMulVec (d0 j) (fun _ ↦ 1))) *ᵥ
        (fun _ ↦ 1) = 0 := by
  have hsum : (∑ j : Fin d, ∑ k : Fin d,
      (Matrix.diagonal (G j k) * (Q k ⊙ Matrix.vecMulVec (d0 j) (fun _ ↦ 1))) *ᵥ
        (fun _ ↦ 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [← Matrix.mulVec_mulVec, Matrix.hadamard_comm, hadamard_colConst_mulVec_one,
        (hQ k).mulVec_one]; ext i; simp [Matrix.mulVec_diagonal]
  rw [hsum, Matrix.mulVec_zero]

/-- Modal-projected second Hadamard derivative reduction under the discrete geometric conservation
law: the `-Q_k` interior part vanishes identically and the boundary block selects the negative face
contribution. -/
theorem leftSlot_dg_second_deriv_eq_surface {nv nf np d : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : Fin d → Fin d → Fin nv → ℝ} {Gf : Fin d → Fin d → Fin nf → ℝ}
    (bfDiag : Fin d → Fin nf → ℝ)
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (d0 : Fin d → Fin nv ⊕ Fin nf → ℝ) :
    -((combinedVandermonde Vv Vf)ᵀ *ᵥ ∑ j : Fin d, ∑ k : Fin d,
        ((Matrix.vecMulVec (d0 j) (fun _ ↦ 1) ⊙
            (-Q k + Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))) *
          Matrix.diagonal (Sum.elim (Gv j k) (Gf j k))) *ᵥ (fun _ ↦ 1)) =
      -∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
        (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ d0 j (Sum.inr m))) := by
  congr 1
  have hrow (B : Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ) (g a : Fin nv ⊕ Fin nf → ℝ) :
      ((Matrix.vecMulVec a (fun _ ↦ 1) ⊙ B) * Matrix.diagonal g) *ᵥ (fun _ ↦ 1) =
        fun r ↦ a r * (B *ᵥ g) r := by
    ext r; simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.hadamard_apply,
      Matrix.vecMulVec_apply, mul_one]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hgcl_zero (j : Fin d) : (∑ k : Fin d, ((Matrix.vecMulVec (d0 j) (fun _ ↦ 1) ⊙ (-Q k)) *
      Matrix.diagonal (Sum.elim (Gv j k) (Gf j k))) *ᵥ (fun _ ↦ 1)) = 0 := by
    simp_rw [hrow]; ext r
    simp only [Finset.sum_apply, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, ← Finset.mul_sum, Pi.zero_apply]
    have hr := congr_fun (hGCL j) r; simp only [Finset.sum_apply, Pi.zero_apply] at hr
    rw [hr, mul_zero, neg_zero]
  have hinner : (∑ j : Fin d, ∑ k : Fin d, ((Matrix.vecMulVec (d0 j) (fun _ ↦ 1) ⊙
        (-Q k + Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))) *
      Matrix.diagonal (Sum.elim (Gv j k) (Gf j k))) *ᵥ (fun _ ↦ 1)) =
      Sum.elim (0 : Fin nv → ℝ) (fun m ↦ ∑ j : Fin d, ∑ k : Fin d,
        Gf j k m * bfDiag k m * d0 j (Sum.inr m)) := by
    simp_rw [Matrix.hadamard_add, Matrix.add_mul, Matrix.add_mulVec, Finset.sum_add_distrib,
      hgcl_zero, Finset.sum_const_zero, zero_add, hrow]
    ext (r | m)
    · simp [Matrix.fromBlocks_mulVec]
    · simp only [Finset.sum_apply, Sum.elim_inr, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        zero_add, Matrix.mulVec_diagonal, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hinner, combinedVandermonde_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero, zero_add]
  have hdiag (j k : Fin d) : Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
      (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ d0 j (Sum.inr m))) =
      fun p ↦ ∑ m : Fin nf, Vf m p * (Gf j k m * bfDiag k m * d0 j (Sum.inr m)) := by
    ext p; rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]; ring
  ext p; simp only [Finset.sum_apply, hdiag]; rw [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Left-slot gauge invariance of `fluctDGRHS` for atmospheric Euler: omitting the purely
left-slot Euler flux `atmosEulerLeftFlux γ φ` simultaneously from the volume flux `atmosECFlux γ φ`
(yielding `atmosECCoreFlux γ φ`) and from the surface numerical flux leaves `fluctDGRHS`
identically unchanged. -/
theorem fluctDGRHS_atmosECFlux_eq_core {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (wv jv : Fin nv → ℝ)
    {Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : Fin 3 → Fin 3 → Fin nv → ℝ} {Gf : Fin 3 → Fin 3 → Fin nf → ℝ}
    {bfDiag : Fin 3 → Fin nf → ℝ} (hQ : ∀ k : Fin 3, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin 3, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (g : (Fin 5 → ℝ) → (Fin 3 → ℝ) → Fin 5 → ℝ)
    (𝒟surf : Fin 3 → Fin nf → Fin 5 → ℝ) (qTilde : Fin nv ⊕ Fin nf → Fin 5 → ℝ)
    (xv : Fin nv → Fin 3 → ℝ) (xf : Fin nf → Fin 3 → ℝ) (α : Fin 5) :
    fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k)) (atmosECFlux γ φ) g
        (fun j m ↦ 𝒟surf j m - atmosEulerLeftFlux γ φ j (qTilde (Sum.inr m)) (xf m))
        qTilde xv xf α =
      fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k))
        (atmosECCoreFlux γ φ) g 𝒟surf qTilde xv xf α := by
  have heq : atmosECFlux γ φ =
      fun j p y q x ↦ atmosECCoreFlux γ φ j p y q x - atmosEulerLeftFlux γ φ j p y := by
    ext j p y q x r; exact atmosECFlux_apply γ φ j p y q x r
  rw [heq]
  exact fluctDGRHS_sub_left_eq Vv Vf wv jv hQ hGCL hSBP (atmosECCoreFlux γ φ)
    (atmosEulerLeftFlux γ φ) g 𝒟surf qTilde xv xf α

/-- Specialization of `fluctDGRHS_atmosECFlux_eq_core` when the surface numerical flux is itself
`atmosECFlux`: replacing `atmosECFlux` by `atmosECCoreFlux` in both volume and surface terms leaves
`fluctDGRHS` identically unchanged. -/
theorem fluctDGRHS_atmosECFlux_surf_eq_core {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (wv jv : Fin nv → ℝ)
    {Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : Fin 3 → Fin 3 → Fin nv → ℝ} {Gf : Fin 3 → Fin 3 → Fin nf → ℝ}
    {bfDiag : Fin 3 → Fin nf → ℝ} (hQ : ∀ k : Fin 3, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin 3, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (g : (Fin 5 → ℝ) → (Fin 3 → ℝ) → Fin 5 → ℝ)
    (qTilde : Fin nv ⊕ Fin nf → Fin 5 → ℝ) (xv : Fin nv → Fin 3 → ℝ)
    (xf : Fin nf → Fin 3 → ℝ) (qExt : Fin nf → Fin 5 → ℝ) (xExt : Fin nf → Fin 3 → ℝ)
    (α : Fin 5) :
    fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k)) (atmosECFlux γ φ) g
        (fun j m ↦ atmosECFlux γ φ j (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
        qTilde xv xf α =
      fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k)) (atmosECCoreFlux γ φ) g
        (fun j m ↦ atmosECCoreFlux γ φ j (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
        qTilde xv xf α := by
  have hsurf : (fun j m ↦ atmosECFlux γ φ j (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m)) =
      fun j m ↦ atmosECCoreFlux γ φ j (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m) -
        atmosEulerLeftFlux γ φ j (qTilde (Sum.inr m)) (xf m) := by
    ext j m r; exact atmosECFlux_apply _ _ _ _ _ _ _ _
  rw [hsurf]
  exact fluctDGRHS_atmosECFlux_eq_core Vv Vf wv jv hQ hGCL hSBP γ φ g
    (fun j m ↦ atmosECCoreFlux γ φ j (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
    qTilde xv xf α

end GaugeInvariance

/-! ### 5. Periodic Multi-Element 3D Atmospheric Entropy Conservation and Non-Vacuity Witness -/

section PeriodicAtmosphericEC

/-- **Periodic Multi-Element 3D Atmospheric DG Exact Entropy Conservation**: on any closed periodic
3D skew-hybridized SBP mesh satisfying constant-exactness, the discrete geometric conservation law,
and entropy-projected state admissibility, the semi-discrete DG scheme using `atmosECFlux γ φ` at
both volume and surface interfaces conserves total discrete entropy (`HasDerivAt ... 0 t`) in the
presence of arbitrary differentiable geopotential `φ` and arbitrary rotation field `ω`. -/
theorem hasDerivAt_totalElementDiscreteEntropy_atmos_periodic_ec
    {κ : Type*} [Fintype κ] {nv nf np : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {φ : (Fin 3 → ℝ) → ℝ} {ω : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ}
    {wv : Fin nv → ℝ} {jv : κ → Fin nv → ℝ}
    {Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : κ → Fin 3 → Fin 3 → Fin nv → ℝ} {Gf : κ → Fin 3 → Fin 3 → Fin nf → ℝ}
    {bfDiag : Fin 3 → Fin nf → ℝ}
    {opp : κ × Fin nf → κ × Fin nf} {wJ : κ × Fin nf → ℝ} {nOut : κ × Fin nf → Fin 3 → ℝ}
    {qTilde : κ → Fin nv ⊕ Fin nf → Fin 5 → ℝ}
    {xv : κ → Fin nv → Fin 3 → ℝ} {xf : κ → Fin nf → Fin 3 → ℝ}
    {qN : ℝ → κ → Fin 5 → Fin np → ℝ} {t : ℝ}
    (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
    (hQ : ∀ m : Fin 3, IsExactForConstants (Q m))
    (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
    (hSBP : ∀ m : Fin 3, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
    (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf,
      (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ atmosStatePosAdmissibleSet φ)
    (hqVol : ∀ k : κ, ∀ r : Fin nv,
      (fun c ↦ (Vv *ᵥ qN t k c) r) ∈ atmosAdmissibleSet (φ (xv k r)))
    (hφ : ∀ k : κ, ∀ r : Fin nv, DifferentiableAt ℝ φ (xv k r))
    (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
    (hn_opp : ∀ f, nOut (opp f) = -nOut f)
    (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
    (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf,
      atmosEntropyVars γ φ (qTilde k r) (Sum.elim (xv k) (xf k) r) =
        fun α ↦ (combinedVandermonde Vv Vf *ᵥ (quadProj Vv wv (jv k) *ᵥ fun v ↦
          atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
    (hode : ∀ k : κ, ∀ α : Fin 5, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        (atmosECFlux γ φ) (atmosSource ω)
        (fun j m ↦ atmosECFlux γ φ j (qTilde k (Sum.inr m)) (xf k m)
          (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
          (xf (opp (k, m)).1 (opp (k, m)).2)) (qTilde k) (xv k) (xf k) α) t) :
    HasDerivAt
      (fun τ ↦ totalElementDiscreteEntropy Vv wv jv (atmosEntropy γ φ) xv (qN τ)) 0 t := by
  have hCS := isConservativeShuffle_atmosECFlux hγ φ
  have hq_inl (k : κ) (r : Fin nv) : qTilde k (Sum.inl r) ∈ atmosAdmissibleSet (φ (xv k r)) := by
    simpa using mem_atmosStatePosAdmissibleSet_iff.mp (hq k (Sum.inl r))
  have hres (k : κ) (r : Fin nv) := spatialEntropyResidual_atmos_eq_zero hγ φ (hq_inl k r) (hφ k r)
  have hη (k : κ) (r : Fin nv) :=
    (isEntropyVarsAt_atmos hγ φ (hqVol k r)).hasFDerivAt.differentiableAt
  have hβ (k : κ) (r : Fin nv) (v : Fin 5 → ℝ) :
      fderiv ℝ (fun q ↦ atmosEntropy γ φ q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r) v =
        atmosEntropyVars γ φ (fun c ↦ (Vv *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v := by
    rw [(isEntropyVarsAt_atmos hγ φ (hqVol k r)).hasFDerivAt.fderiv, dotProductCLM_apply]
  have hec := hasDerivAt_totalElementDiscreteEntropy_periodic_ec (A := atmosA) (h := atmosH γ φ)
    hM hQ hGCL hSBP hCS hres hq hopp hwJ_opp hn_opp hWeight hβproj hη hβ hCS hode
  have hzero : (∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
      entropyProduction (atmosEntropyVars γ φ) atmosA (atmosH γ φ) (atmosSource ω)
        (atmosEntropyFlux γ φ) (qTilde k (Sum.inl r)) (xv k r)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [entropyProduction_atmos_eq_zero hγ φ ω (hq_inl k r) (hφ k r), mul_zero]
  rwa [hzero] at hec

/-- Concrete `γ = 7 / 5` non-vacuity witness on two distinct admissible 3D atmospheric states with
distinct geopotential heights `φ x₁ ≠ φ x₂`, verifying that `atmosECFlux` is nonzero, genuinely
nonsymmetric due to gravity, consistent, and satisfies the conservative entropy shuffle. -/
theorem witness_atmosECFlux_nonvacuity :
    let γ : ℝ := 7 / 5
    let φ := sampleAtmosGeopotential
    let q₁ : Fin 5 → ℝ := sampleAtmosState
    let x₁ : Fin 3 → ℝ := ![0, 0, 0]
    let q₂ : Fin 5 → ℝ := ![2, 4, 2, 8, 60]
    let x₂ : Fin 3 → ℝ := ![0, 0, 1]
    (q₁, x₁) ∈ atmosStatePosAdmissibleSet φ ∧ (q₂, x₂) ∈ atmosStatePosAdmissibleSet φ ∧
      φ x₁ ≠ φ x₂ ∧ atmosECFlux γ φ 2 q₁ x₁ q₂ x₂ ≠ 0 ∧
      atmosECCoreFlux γ φ 2 q₁ x₁ q₂ x₂ ≠ atmosECCoreFlux γ φ 2 q₂ x₂ q₁ x₁ ∧
      atmosECFlux γ φ 2 q₁ x₁ q₂ x₂ ≠ atmosECFlux γ φ 2 q₂ x₂ q₁ x₁ ∧
      IsConsistentFluctuation (atmosStatePosAdmissibleSet φ) (atmosECFlux γ φ 2) ∧
      IsConservativeShuffle (atmosStatePosAdmissibleSet φ) (atmosEntropyVars γ φ)
        (atmosEntropyFlux γ φ 2) (atmosECFlux γ φ 2) := by
  intro γ φ q₁ x₁ q₂ x₂; have hγ : 1 < γ := by norm_num [γ]
  have hq₁ : (q₁, x₁) ∈ atmosStatePosAdmissibleSet φ := by
    rw [mem_atmosStatePosAdmissibleSet_iff, mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [q₁, sampleAtmosState_def, φ, sampleAtmosGeopotential_def, x₁]
  have hq₂ : (q₂, x₂) ∈ atmosStatePosAdmissibleSet φ := by
    rw [mem_atmosStatePosAdmissibleSet_iff, mem_atmosAdmissibleSet_iff, Fin.sum_univ_three]
    norm_num [q₂, φ, sampleAtmosGeopotential_def, x₂]
  have hφ_ne : φ x₁ ≠ φ x₂ := by norm_num [φ, sampleAtmosGeopotential_def, x₁, x₂]
  have hfl_ne_zero : atmosECFlux γ φ 2 q₁ x₁ q₂ x₂ ≠ 0 := fun hz ↦ by
    have h0 := congr_fun hz 0
    simp only [atmosECFlux_apply, atmosECCoreFlux_zero, atmosEulerLeftFlux_apply, Fin.castSucc_zero,
      atmosH_zero, Pi.zero_apply, atmosMassFluxStar_def, twoPointAvg_def, atmosVelocity_apply] at h0
    have hlm : (1 : ℝ) ≤ Real.logarithmicMean (q₁ 0) (q₂ 0) := by
      have hm := Real.min_le_logarithmicMean (a := q₁ 0) (b := q₂ 0)
        (by norm_num [q₁, sampleAtmosState_def]) (by norm_num [q₂])
      have hmin : min (q₁ 0) (q₂ 0) = 1 := by norm_num [q₁, sampleAtmosState_def, q₂]
      linarith
    norm_num [q₁, sampleAtmosState_def, q₂] at h0 hlm; linarith
  have hcore_nonsymm :
      atmosECCoreFlux γ φ 2 q₁ x₁ q₂ x₂ ≠ atmosECCoreFlux γ φ 2 q₂ x₂ q₁ x₁ := fun heq ↦ by
    have h3 := congr_fun heq (momIdx 2)
    simp only [atmosECCoreFlux_momIdx, ↓reduceIte, atmosMassFluxStar_comm q₂ q₁,
      twoPointAvg_comm (atmosVelocity q₂ 2), atmosPressureStar_comm γ φ q₂ x₂,
      twoPointJump_swap (φ x₁) (φ x₂)] at h3
    have hr1 := atmosRhoHat_pos hγ hq₁ hq₂; have hr2 := atmosRhoHat_pos hγ hq₂ hq₁
    have hj : twoPointJump (φ x₁) (φ x₂) = 981 / 100 := by
      rw [twoPointJump_def]; norm_num [φ, sampleAtmosGeopotential_def, x₁, x₂]
    rw [hj] at h3; linarith
  have hfl_nonsymm :
      atmosECFlux γ φ 2 q₁ x₁ q₂ x₂ ≠ atmosECFlux γ φ 2 q₂ x₂ q₁ x₁ := fun heq ↦ by
    have h0 := congr_fun heq 0
    simp only [atmosECFlux_apply, atmosECCoreFlux_zero, atmosEulerLeftFlux_apply,
      Fin.castSucc_zero, atmosH_zero, atmosMassFluxStar_comm q₂ q₁] at h0
    norm_num [q₁, sampleAtmosState_def, q₂] at h0
  exact ⟨hq₁, hq₂, hφ_ne, hfl_ne_zero, hcore_nonsymm, hfl_nonsymm,
    isConsistentFluctuation_atmosECFlux hγ φ 2, isConservativeShuffle_atmosECFlux hγ φ 2⟩

end PeriodicAtmosphericEC

end

end Papers.arxiv_2110_15920
