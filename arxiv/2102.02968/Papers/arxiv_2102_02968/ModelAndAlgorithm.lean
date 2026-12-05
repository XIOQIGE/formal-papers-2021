module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas, "Resource Allocation and Scheduling in
   Non-coherent User-centric Cell-free MIMO", arXiv:2102.02968 (v1),
   https://arxiv.org/abs/2102.02968. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2102_02968.ChannelAndClustering
public import Papers.arxiv_2102_02968.ResourceAllocation

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Channel Model, Ward HAC Construction, Bisection Search, and Complexity (`arXiv:2102.02968v1`)

This module formalizes the remaining analytical and algorithmic components of
`main.tex` (`arXiv:2102.02968v1`) under standard Lean axioms:

1. **LMMSE channel estimate under orthogonal pilot groups** (Section II-B):
   closed-form evaluation `lmmseChannelEst_eq_of_orthogonal_pilots` on the received pilot matrix
   `pilotSignal`.
2. **Downlink signal model and effective rate identities** (Sections II-B, III-A):
   true-channel decomposition `downlinkSignal_eq_trueChannel`, indicator reduction
   `downlinkSignal_eq_of_indicator`, nonnegativity `effectiveRate_nonneg`, perfect-CSI reduction
   `effectiveRate_eq_actualRate_of_perfect_csi`, and weighted sum-rate scaling
   `sum_weighted_effectiveRate_eq_mul_wsrP1`.
3. **Complete Proposition 1 — Ward HAC dendrogram construction** (Section II-C):
   Ward merge distance `wardDist`, the Lance–Williams recursion `wardDist_lance_williams`,
   reducibility `wardDist_reducible`, greedy Ward dendrogram construction `exists_ward_dendrogram`
   satisfying `IsWardHeightTree`, and end-to-end Steps 1–5 in
   `proposition1_ward_hac_pilot_assignment`.
4. **Section IV-A bisection search for `\mu_r` via spectral decomposition**:
   per-RRH power function `rrhPowerOfMu`, spectral norm identity
   `norm_sq_inv_add_smul_one_eq_spectral_sum`, continuity, antitonicity, strict antitonicity,
   inverse-square decay `rrhPowerOfMu_le_div_sq`, and complementary-slackness existence and
   uniqueness `exists_bisection_mu_complementary_slackness`.
5. **Existence of fixed-weight BCD step and convergent sequence** (Algorithm 1, Section IV-B):
   `exists_isBCDFixedWeightStep` via compactness of active beamformers and
   `exists_convergent_bcdSeq`.
6. **Section IV-B complexity counting and repaired bound**:
   cluster double counting `sum_card_servedUsers_eq_sum_card_servingCluster`, scheduled-user cap
   `card_scheduledUsers_le_mul`, and the repaired WMMSE bound `wmmse_complexity_repaired_bound`.
-/

public section

namespace Papers.arxiv_2102_02968

open PaperLib
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder Topology

/-! ### 1. LMMSE Channel Estimate under Orthogonal Pilot Groups -/

section LMMSEChannelEstimate

private lemma dotProduct_self_eq_one_of_norm_one {τp : ℕ} {v : EuclideanSpace ℂ (Fin τp)}
    (hv : ‖v‖ = 1) : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have hsq : ∑ t : Fin τp, ‖v t‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq v, hv, one_pow]
  have hsum : star v.ofLp ⬝ᵥ v.ofLp = ∑ t : Fin τp, ((‖v t‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]

private lemma crossBasis_mul_kronecker_aux {M τp : ℕ} (ϕ ψ : Fin τp → ℂ) :
    (Matrix.of fun i : Fin M ↦ fun p : Fin τp × Fin M ↦
        star (ϕ p.1) * if i = p.2 then 1 else 0) *
      Matrix.kronecker (Matrix.vecMulVec ψ (star ψ)) (1 : Matrix (Fin M) (Fin M) ℂ) =
      (star ϕ ⬝ᵥ ψ) • Matrix.of fun i : Fin M ↦ fun p : Fin τp × Fin M ↦
        star (ψ p.1) * if i = p.2 then 1 else 0 := by
  ext i p
  rcases p with ⟨t₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kronecker, Matrix.kronecker_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply]
  have hinner : ∀ t₁ : Fin τp,
      (∑ j₁ : Fin M,
        (star (ϕ t₁) * if i = j₁ then (1 : ℂ) else 0) *
          (ψ t₁ * star (ψ t₂) * if j₁ = j₂ then (1 : ℂ) else 0)) =
        (star (ϕ t₁) * ψ t₁) * (star (ψ t₂) * if i = j₂ then (1 : ℂ) else 0) := by
    intro t₁
    have hterm : ∀ j₁ : Fin M,
        (star (ϕ t₁) * if i = j₁ then (1 : ℂ) else 0) *
          (ψ t₁ * star (ψ t₂) * if j₁ = j₂ then (1 : ℂ) else 0) =
          if i = j₁ then
            (star (ϕ t₁) * ψ t₁) * (star (ψ t₂) * if i = j₂ then (1 : ℂ) else 0)
          else 0 := by
      intro j₁
      by_cases hij : i = j₁
      · subst hij; simp [mul_left_comm, mul_comm]
      · simp [hij]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Finset.sum_congr rfl fun t₁ _ ↦ hinner t₁).trans ?_
  rw [← Finset.sum_mul]

private lemma crossBasis_mulVec_vecPilotSignal {M τp : ℕ} (ϕ : Fin τp → ℂ)
    (Y : Matrix (Fin M) (Fin τp) ℂ) :
    (Matrix.of fun i : Fin M ↦ fun p : Fin τp × Fin M ↦
        star (ϕ p.1) * if i = p.2 then 1 else 0) *ᵥ vecPilotSignal Y =
      Y *ᵥ star ϕ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, vecPilotSignal_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hterm : ∀ j : Fin M,
      (star (ϕ t) * if i = j then (1 : ℂ) else 0) * Y j t =
        if i = j then Y i t * star (ϕ t) else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Closed-form LMMSE channel estimate under orthogonal pilot groups (Section II-B):
when co-pilot users share the same unit-norm pilot sequence and transmit power while non-co-pilot
users employ orthogonal pilots, `lmmseChannelEst` reduces to the contaminated sum of co-pilot
channels plus scaled projected noise. -/
theorem lmmseChannelEst_eq_of_orthogonal_pilots {B U P : Type*} [Fintype U] [DecidableEq P]
    (M τp : ℕ) (pilotOf : U → P) (pPilot : U → ℝ) (β : B → U → ℝ)
    (h : B → U → EuclideanSpace ℂ (Fin M)) (Φ : U → EuclideanSpace ℂ (Fin τp))
    (Z : B → Matrix (Fin M) (Fin τp) ℂ) (σZSq : ℝ) (r : B) (u : U)
    (hSame : ∀ u' ∈ coPilotUsers pilotOf u, Φ u' = Φ u ∧ pPilot u' = pPilot u)
    (hOrth : ∀ u' ∉ coPilotUsers pilotOf u, star (Φ u').ofLp ⬝ᵥ (Φ u).ofLp = 0)
    (hNorm : ‖Φ u‖ = 1) (hNonneg : ∀ u', 0 ≤ pPilot u' ∧ 0 ≤ β r u')
    (hp : 0 < pPilot u) (hσ : 0 < σZSq) :
    lmmseChannelEst M τp pPilot β Φ σZSq (pilotSignal pPilot h Φ Z) r u =
      ((β r u / ((∑ u' ∈ coPilotUsers pilotOf u, β r u') + σZSq / pPilot u) : ℝ) : ℂ) •
        ((∑ u' ∈ coPilotUsers pilotOf u, h r u') +
          (((Real.sqrt (pPilot u))⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (Z r *ᵥ star (Φ u).ofLp)) := by
  classical
  let K : Matrix (Fin M) (Fin τp × Fin M) ℂ :=
    Matrix.of fun i p ↦ star (Φ u p.1) * if i = p.2 then 1 else 0
  let Rru := pilotCrossCov M τp (pPilot u) (β r u) (Φ u)
  let Rr := pilotCovMat M τp pPilot β Φ σZSq r
  let S : ℝ := (∑ u' ∈ coPilotUsers pilotOf u, β r u') + σZSq / pPilot u
  have hS_pos : 0 < S := by
    have hsum_nn : 0 ≤ ∑ u' ∈ coPilotUsers pilotOf u, β r u' :=
      Finset.sum_nonneg fun u' _ ↦ (hNonneg u').2
    have hdiv : 0 < σZSq / pPilot u := div_pos hσ hp
    linarith
  have hdot_orth : ∀ u' ∉ coPilotUsers pilotOf u, star (Φ u).ofLp ⬝ᵥ (Φ u').ofLp = 0 := by
    intro u' hu'
    have h0 := congrArg star (hOrth u' hu')
    simpa [dotProduct, star_sum, star_mul, mul_comm] using h0
  have hK_mul_term : ∀ u' : U,
      ((pPilot u' * β r u' : ℝ) : ℂ) •
        (K * Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
          (1 : Matrix (Fin M) (Fin M) ℂ)) =
        if u' ∈ coPilotUsers pilotOf u then ((pPilot u * β r u' : ℝ) : ℂ) • K else 0 := by
    intro u'
    rw [crossBasis_mul_kronecker_aux]
    by_cases hu' : u' ∈ coPilotUsers pilotOf u
    · obtain ⟨hΦ, hp'⟩ := hSame u' hu'
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hu' h'), hΦ, hp',
        dotProduct_self_eq_one_of_norm_one hNorm, one_smul]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hu'), hdot_orth u' hu', zero_smul, smul_zero]
  have hK_mul_Rr : K * Rr = ((pPilot u * S : ℝ) : ℂ) • K := by
    have hsum_eq : (∑ u' : U,
        ((pPilot u' * β r u' : ℝ) : ℂ) •
          (K * Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
            (1 : Matrix (Fin M) (Fin M) ℂ))) =
        ((pPilot u * ∑ u' ∈ coPilotUsers pilotOf u, β r u' : ℝ) : ℂ) • K := by
      simp_rw [hK_mul_term, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul,
        ← Complex.ofReal_sum, ← Finset.mul_sum]
    calc K * Rr
        = (∑ u' : U, ((pPilot u' * β r u' : ℝ) : ℂ) •
            (K * Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
              (1 : Matrix (Fin M) (Fin M) ℂ))) +
            ((σZSq : ℝ) : ℂ) • K := by
          simp only [Rr, pilotCovMat_def, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
            Matrix.mul_one]
      _ = ((pPilot u * ∑ u' ∈ coPilotUsers pilotOf u, β r u' : ℝ) : ℂ) • K +
            ((σZSq : ℝ) : ℂ) • K := by rw [hsum_eq]
      _ = ((pPilot u * S : ℝ) : ℂ) • K := by
          rw [← add_smul, ← Complex.ofReal_add]
          congr 2; dsimp only [S]; field_simp [hp.ne']
  have hRr_pd : Rr.PosDef :=
    posDef_pilotCovMat M τp Φ r (fun u' ↦ (hNonneg u').1) (fun u' ↦ (hNonneg u').2) hσ
  let _ : Invertible Rr := hRr_pd.isUnit.invertible
  have hpS_pos : 0 < pPilot u * S := mul_pos hp hS_pos
  have hK_inv : K * Rr⁻¹ = (((pPilot u * S)⁻¹ : ℝ) : ℂ) • K := by
    have hmul : K = ((pPilot u * S : ℝ) : ℂ) • (K * Rr⁻¹) := by
      calc K = K * (Rr * Rr⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = (K * Rr) * Rr⁻¹ := by rw [Matrix.mul_assoc]
        _ = ((pPilot u * S : ℝ) : ℂ) • (K * Rr⁻¹) := by rw [hK_mul_Rr, Matrix.smul_mul]
    calc K * Rr⁻¹
        = (((pPilot u * S : ℝ) : ℂ)⁻¹ * ((pPilot u * S : ℝ) : ℂ)) • (K * Rr⁻¹) := by
          rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpS_pos.ne'), one_smul]
      _ = (((pPilot u * S)⁻¹ : ℝ) : ℂ) • K := by
          rw [mul_smul, ← hmul, ← Complex.ofReal_inv]
  have hRru_inv : Rru * Rr⁻¹ = ((Real.sqrt (pPilot u) * β r u / (pPilot u * S) : ℝ) : ℂ) • K := by
    have hRru_def : Rru = ((Real.sqrt (pPilot u) * β r u : ℝ) : ℂ) • K := by
      simpa [Rru, K] using pilotCrossCov_def M τp (pPilot u) (β r u) (Φ u)
    rw [hRru_def, Matrix.smul_mul, hK_inv, smul_smul, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hY_mul : pilotSignal pPilot h Φ Z r *ᵥ star (Φ u).ofLp =
      ((Real.sqrt (pPilot u) : ℝ) : ℂ) • (∑ u' ∈ coPilotUsers pilotOf u, (h r u').ofLp) +
        Z r *ᵥ star (Φ u).ofLp := by
    rw [pilotSignal_def, Matrix.add_mulVec, Matrix.sum_mulVec]
    congr 1
    have hterm : ∀ u' : U,
        (((Real.sqrt (pPilot u') : ℝ) : ℂ) •
          Matrix.vecMulVec (h r u').ofLp (Φ u').ofLp) *ᵥ star (Φ u).ofLp =
          if u' ∈ coPilotUsers pilotOf u then
            ((Real.sqrt (pPilot u) : ℝ) : ℂ) • (h r u').ofLp
          else 0 := by
      intro u'
      have hvm : Matrix.vecMulVec (h r u').ofLp (Φ u').ofLp *ᵥ star (Φ u).ofLp =
          (star (Φ u).ofLp ⬝ᵥ (Φ u').ofLp) • (h r u').ofLp := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Pi.star_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [Matrix.smul_mulVec, hvm]
      by_cases hu' : u' ∈ coPilotUsers pilotOf u
      · obtain ⟨hΦ, hp'⟩ := hSame u' hu'
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hu' h'), hΦ, hp',
          dotProduct_self_eq_one_of_norm_one hNorm, one_smul]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hu'), hdot_orth u' hu', zero_smul, smul_zero]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.smul_sum]
  have hsqrt_pos : 0 < Real.sqrt (pPilot u) := Real.sqrt_pos.mpr hp
  have hsqrt_sq : Real.sqrt (pPilot u) * Real.sqrt (pPilot u) = pPilot u :=
    Real.mul_self_sqrt hp.le
  have hcoef1 : Real.sqrt (pPilot u) * β r u / (pPilot u * S) * Real.sqrt (pPilot u) =
      β r u / S := by
    calc Real.sqrt (pPilot u) * β r u / (pPilot u * S) * Real.sqrt (pPilot u)
        = (Real.sqrt (pPilot u) * Real.sqrt (pPilot u)) * β r u / (pPilot u * S) := by ring
      _ = pPilot u * β r u / (pPilot u * S) := by rw [hsqrt_sq]
      _ = β r u / S := by field_simp [hp.ne', hS_pos.ne']
  have hcoef2 : Real.sqrt (pPilot u) * β r u / (pPilot u * S) =
      (β r u / S) * (Real.sqrt (pPilot u))⁻¹ := by
    calc Real.sqrt (pPilot u) * β r u / (pPilot u * S)
        = Real.sqrt (pPilot u) * β r u / (Real.sqrt (pPilot u) * Real.sqrt (pPilot u) * S) := by
          rw [hsqrt_sq]
      _ = (β r u / S) * (Real.sqrt (pPilot u))⁻¹ := by
          field_simp [hsqrt_pos.ne', hS_pos.ne']
  apply WithLp.ofLp_injective 2
  rw [lmmseChannelEst_def, WithLp.ofLp_toLp]
  change (Rru * Rr⁻¹) *ᵥ vecPilotSignal (pilotSignal pPilot h Φ Z r) = _
  rw [hRru_inv, Matrix.smul_mulVec, crossBasis_mulVec_vecPilotSignal, hY_mul, smul_add, smul_smul,
    ← Complex.ofReal_mul, hcoef1, hcoef2, Complex.ofReal_mul, mul_smul]
  dsimp only [S]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sum, smul_add]

end LMMSEChannelEstimate

/-! ### 2. Downlink Signal Model & Effective Rate Identities -/

section DownlinkAndRate

variable {B U : Type*} {M : ℕ}

/-- Rewriting `downlinkSignal` in terms of the true channels `hTrue r u = hHat r u + e r u`. -/
theorem downlinkSignal_eq_trueChannel [Fintype B] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (s : B → U → ℝ) (hTrue hHat e w : B → U → EuclideanSpace ℂ (Fin M))
    (x : B → U → ℂ) (z : U → ℂ) (hTrue_eq : ∀ r u, hTrue r u = hHat r u + e r u) (u : U) :
    downlinkSignal C E s hHat e w x z u =
      (∑ r ∈ C u, (Real.sqrt (s r u) : ℂ) * ⟪hTrue r u, w r u⟫_ℂ * x r u) +
        (∑ r' : B, ∑ u' ∈ (E r').erase u,
          (Real.sqrt (s r' u') : ℂ) * ⟪hTrue r' u, w r' u'⟫_ℂ * x r' u') +
        z u := by
  rw [downlinkSignal_def]
  simp_rw [hTrue_eq, inner_add_left]

/-- Under the binary indicator relation `s r u = 1_{w r u ≠ 0}`, `downlinkSignal` coincides with
the all-ones scheduling assignment. -/
theorem downlinkSignal_eq_of_indicator [Fintype B] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) {s : B → U → ℝ} (hHat e : B → U → EuclideanSpace ℂ (Fin M))
    {w : B → U → EuclideanSpace ℂ (Fin M)} (x : B → U → ℂ) (z : U → ℂ)
    (hs : ∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1)) (u : U) :
    downlinkSignal C E s hHat e w x z u =
      downlinkSignal C E (fun _ _ ↦ 1) hHat e w x z u := by
  have hterm : ∀ r₁ u₁ r₂ u₂,
      (Real.sqrt (s r₁ u₁) : ℂ) * (⟪hHat r₂ u₂, w r₁ u₁⟫_ℂ + ⟪e r₂ u₂, w r₁ u₁⟫_ℂ) * x r₁ u₁ =
        (Real.sqrt (1 : ℝ) : ℂ) * (⟪hHat r₂ u₂, w r₁ u₁⟫_ℂ + ⟪e r₂ u₂, w r₁ u₁⟫_ℂ) * x r₁ u₁ := by
    intro r₁ u₁ r₂ u₂
    by_cases hw : w r₁ u₁ = 0
    · simp [hw]
    · rw [(hs r₁ u₁).2 hw]
  rw [downlinkSignal_def, downlinkSignal_def]
  congr 2
  · exact Finset.sum_congr rfl fun r _ ↦ hterm r u r u
  · exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun u' _ ↦ hterm r' u' r' u

/-- Under PSD estimation error covariances `Θ`, nonnegative scheduling variables `s`, positive
noise variance `σZSq`, and valid frame parameters `0 < τd`, `τp ≤ τd`, `effectiveRate` is
nonnegative. -/
theorem effectiveRate_nonneg [Fintype B] [DecidableEq U] (C : U → Finset B) (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq τd τp : ℝ} {s : B → U → ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef)
    (hs : ∀ r' u', 0 ≤ s r' u') (hσ : 0 < σZSq) (hτd : 0 < τd) (hτp : τp ≤ τd)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    0 ≤ effectiveRate C E hHat Θ σZSq τd τp s w u := by
  rw [effectiveRate_def]
  have hfrac : 0 ≤ (τd - τp) / τd := div_nonneg (sub_nonneg.mpr hτp) hτd.le
  have hnum : 0 ≤ ∑ r ∈ C u, s r u * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hs r u) (sq_nonneg _)
  have hden : 0 < denomA E hHat Θ σZSq s w u := denomA_pos E hHat Θ hΘ hs hσ w u
  exact mul_nonneg hfrac (Real.log_nonneg (by linarith [div_nonneg hnum hden.le]))

/-- Under perfect CSI (`hHat = hTrue`, `Θ = 0`), `effectiveRate` reduces to `actualRate`. -/
theorem effectiveRate_eq_actualRate_of_perfect_csi [Fintype B] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hTrue : B → U → EuclideanSpace ℂ (Fin M)) (σZSq τd τp : ℝ)
    (s : B → U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    effectiveRate C E hTrue 0 σZSq τd τp s w u = actualRate C E hTrue σZSq τd τp s w u :=
  (actualRate_eq_effectiveRate_zero C E hTrue σZSq τd τp s w u).symm

/-- The weighted sum of effective rates equals the pilot-overhead prefactor times `wsrP1`. -/
theorem sum_weighted_effectiveRate_eq_mul_wsrP1 [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq τd τp : ℝ) (δ : U → ℝ) (s : B → U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) :
    ∑ u : U, δ u * effectiveRate C E hHat Θ σZSq τd τp s w u =
      ((τd - τp) / τd) * wsrP1 C E hHat Θ σZSq δ s w := by
  rw [wsrP1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [effectiveRate_def]
  ring

end DownlinkAndRate

/-! ### 3. Complete Proposition 1 — Ward HAC Dendrogram Construction -/

section WardHACConstruction

/-- Ward's minimum-variance linkage distance between clusters `A` and `B` of planar locations
`loc : U → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wardDist {U : Type*} (loc : U → EuclideanSpace ℝ (Fin 2)) (A B : Finset U) : ℝ :=
  ((A.card : ℝ) * (B.card : ℝ) / ((A.card : ℝ) + (B.card : ℝ))) *
    ‖A.centroid ℝ loc - B.centroid ℝ loc‖ ^ 2

/-- Definitional unfolding of `wardDist`. -/
theorem wardDist_def {U : Type*} (loc : U → EuclideanSpace ℝ (Fin 2)) (A B : Finset U) :
    wardDist loc A B =
      ((A.card : ℝ) * (B.card : ℝ) / ((A.card : ℝ) + (B.card : ℝ))) *
        ‖A.centroid ℝ loc - B.centroid ℝ loc‖ ^ 2 := by
  rw [wardDist]

/-- `wardDist` is always nonnegative. -/
theorem wardDist_nonneg {U : Type*} (loc : U → EuclideanSpace ℝ (Fin 2)) (A B : Finset U) :
    0 ≤ wardDist loc A B := by
  rw [wardDist_def]
  positivity

/-- `wardDist` is symmetric in its two cluster arguments. -/
theorem wardDist_symm {U : Type*} (loc : U → EuclideanSpace ℝ (Fin 2)) (A B : Finset U) :
    wardDist loc A B = wardDist loc B A := by
  rw [wardDist_def, wardDist_def, mul_comm (A.card : ℝ), add_comm (A.card : ℝ), norm_sub_rev]

private lemma sum_eq_card_smul_centroid_aux {U : Type*} {s : Finset U} (hs : s.Nonempty)
    (loc : U → EuclideanSpace ℝ (Fin 2)) :
    ∑ u ∈ s, loc u = (s.card : ℝ) • s.centroid ℝ loc := by
  have h0 : ∑ u ∈ s, (loc u - s.centroid ℝ loc) = 0 := s.sum_sub_centroid ℝ hs loc
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ s.card,
    sub_eq_zero] at h0
  exact h0

private lemma norm_sq_affine_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (hsum : α + β = 1) (u v : E) :
    ‖α • u + β • v‖ ^ 2 = α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 - α * β * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2) * hsum

/-- Lance–Williams recursion for Ward's minimum-variance linkage distance: for disjoint nonempty
clusters `A, B` and a nonempty cluster `C`, `wardDist loc (A ∪ B) C` is expressed linearly in
`wardDist loc A C`, `wardDist loc B C`, and `wardDist loc A B`. -/
theorem wardDist_lance_williams {U : Type*} [DecidableEq U]
    (loc : U → EuclideanSpace ℝ (Fin 2)) {A B C : Finset U} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    wardDist loc (A ∪ B) C =
      (((A.card : ℝ) + (C.card : ℝ)) * wardDist loc A C +
        ((B.card : ℝ) + (C.card : ℝ)) * wardDist loc B C -
        (C.card : ℝ) * wardDist loc A B) /
        ((A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ)) := by
  let a : ℝ := (A.card : ℝ)
  let b : ℝ := (B.card : ℝ)
  let c : ℝ := (C.card : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr hB.card_pos
  have hc : 0 < c := Nat.cast_pos.mpr hC.card_pos
  have hab : 0 < a + b := add_pos ha hb
  have hac : 0 < a + c := add_pos ha hc
  have hbc : 0 < b + c := add_pos hb hc
  have habc : 0 < a + b + c := add_pos hab hc
  have hAB_ne : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  let μA := A.centroid ℝ loc
  let μB := B.centroid ℝ loc
  let μC := C.centroid ℝ loc
  let μAB := (A ∪ B).centroid ℝ loc
  have hsum_rel : (a + b) • μAB = a • μA + b • μB := by
    have h1 := sum_eq_card_smul_centroid_aux hAB_ne loc
    have h2 := sum_eq_card_smul_centroid_aux hA loc
    have h3 := sum_eq_card_smul_centroid_aux hB loc
    rw [Finset.sum_union hAB, h2, h3, Finset.card_union_of_disjoint hAB, Nat.cast_add] at h1
    exact h1.symm
  have hcomb : μAB - μC = (a / (a + b)) • (μA - μC) + (b / (a + b)) • (μB - μC) := by
    have hscaled : (a + b) • (μAB - μC) = a • (μA - μC) + b • (μB - μC) := by
      rw [smul_sub, hsum_rel, add_smul, smul_sub, smul_sub]
      abel
    calc μAB - μC
        = (a + b)⁻¹ • ((a + b) • (μAB - μC)) := by
          rw [smul_smul, inv_mul_cancel₀ hab.ne', one_smul]
      _ = (a + b)⁻¹ • (a • (μA - μC) + b • (μB - μC)) := by rw [hscaled]
      _ = (a / (a + b)) • (μA - μC) + (b / (a + b)) • (μB - μC) := by
          rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hαβ : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
  have hnorm : ‖μAB - μC‖ ^ 2 =
      (a / (a + b)) * ‖μA - μC‖ ^ 2 + (b / (a + b)) * ‖μB - μC‖ ^ 2 -
        (a / (a + b)) * (b / (a + b)) * ‖μA - μB‖ ^ 2 := by
    have hsub : (μA - μC) - (μB - μC) = μA - μB := sub_sub_sub_cancel_right μA μB μC
    rw [hcomb, norm_sq_affine_comb hαβ (μA - μC) (μB - μC), hsub]
  rw [wardDist_def, wardDist_def, wardDist_def, wardDist_def, Finset.card_union_of_disjoint hAB,
    Nat.cast_add]
  change ((a + b) * c / ((a + b) + c)) * ‖μAB - μC‖ ^ 2 =
    ((a + c) * (a * c / (a + c) * ‖μA - μC‖ ^ 2) +
      (b + c) * (b * c / (b + c) * ‖μB - μC‖ ^ 2) -
      c * (a * b / (a + b) * ‖μA - μB‖ ^ 2)) / (a + b + c)
  rw [hnorm]
  field_simp [hab.ne', hac.ne', hbc.ne', habc.ne']

/-- Reducibility of Ward's linkage distance: merging a minimum-distance pair `(A, B)` never
creates a distance to a third cluster `C` smaller than `wardDist loc A B`. -/
theorem wardDist_reducible {U : Type*} [DecidableEq U]
    (loc : U → EuclideanSpace ℝ (Fin 2)) {A B C : Finset U} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (h1 : wardDist loc A B ≤ wardDist loc A C) (h2 : wardDist loc A B ≤ wardDist loc B C) :
    wardDist loc A B ≤ wardDist loc (A ∪ B) C := by
  rw [wardDist_lance_williams loc hAB hA hB hC]
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hb : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hc : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hden : 0 < (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

/-- Predicate asserting that every internal merge node of a `ProbabilityTheory.LinkageTree` carries
the exact Ward linkage merge height between its left and right leaf clusters. -/
def IsWardHeightTree {U : Type*} [DecidableEq U] (loc : U → EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.LinkageTree U → Prop
  | .leaf _ => True
  | .merge h l r =>
      h = wardDist loc l.leaves r.leaves ∧ IsWardHeightTree loc l ∧ IsWardHeightTree loc r

/-- Every leaf node satisfies `IsWardHeightTree`. -/
@[simp]
theorem isWardHeightTree_leaf {U : Type*} [DecidableEq U] (loc : U → EuclideanSpace ℝ (Fin 2))
    (x : U) : IsWardHeightTree loc (.leaf x) := by
  rw [IsWardHeightTree]
  trivial

/-- Characterization of `IsWardHeightTree` on a merge node. -/
@[simp, grind =]
theorem isWardHeightTree_merge_iff {U : Type*} [DecidableEq U]
    (loc : U → EuclideanSpace ℝ (Fin 2)) (h : ℝ) (l r : ProbabilityTheory.LinkageTree U) :
    IsWardHeightTree loc (.merge h l r) ↔
      h = wardDist loc l.leaves r.leaves ∧ IsWardHeightTree loc l ∧ IsWardHeightTree loc r := by
  rw [IsWardHeightTree]

private lemma exists_ward_dendrogram_forest {U : Type*} [DecidableEq U]
    (loc : U → EuclideanSpace ℝ (Fin 2)) :
    ∀ (n : ℕ) (F : Fin (n + 1) → ProbabilityTheory.LinkageTree U),
      (∀ i, (F i).IsDendrogram ∧ IsWardHeightTree loc (F i)) →
      (∀ i j, i ≠ j → Disjoint (F i).leaves (F j).leaves) →
      (∀ k i j, i ≠ j → (F k).nodeHeight ≤ wardDist loc (F i).leaves (F j).leaves) →
      ∃ t : ProbabilityTheory.LinkageTree U,
        t.IsDendrogram ∧ IsWardHeightTree loc t ∧
          t.leaves = Finset.univ.biUnion (fun i ↦ (F i).leaves)
  | 0, F, hTree, _, _ => by
      refine ⟨F 0, (hTree 0).1, (hTree 0).2, ?_⟩
      ext x
      simp
  | n + 1, F, hTree, hDisj, hHeight => by
      classical
      let pairs : Finset (Fin (n + 2) × Fin (n + 2)) :=
        (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
      have hpairs_ne : pairs.Nonempty :=
        ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, Fin.zero_ne_one⟩⟩
      obtain ⟨⟨i₀, j₀⟩, hp₀, hmin⟩ := Finset.exists_min_image pairs
        (fun p ↦ wardDist loc (F p.1).leaves (F p.2).leaves) hpairs_ne
      have hij₀ : i₀ ≠ j₀ := (Finset.mem_filter.mp hp₀).2
      have hmin' : ∀ i j, i ≠ j →
          wardDist loc (F i₀).leaves (F j₀).leaves ≤ wardDist loc (F i).leaves (F j).leaves := by
        intro i j hij
        exact hmin (i, j) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩)
      let h : ℝ := wardDist loc (F i₀).leaves (F j₀).leaves
      let tNew : ProbabilityTheory.LinkageTree U := .merge h (F i₀) (F j₀)
      have htNew_dend : tNew.IsDendrogram := by
        rw [ProbabilityTheory.LinkageTree.isDendrogram_merge_iff]
        exact ⟨hDisj i₀ j₀ hij₀, wardDist_nonneg loc _ _, hHeight i₀ i₀ j₀ hij₀,
          hHeight j₀ i₀ j₀ hij₀, (hTree i₀).1, (hTree j₀).1⟩
      have htNew_ward : IsWardHeightTree loc tNew := by
        rw [isWardHeightTree_merge_iff]
        exact ⟨rfl, (hTree i₀).2, (hTree j₀).2⟩
      have hcard_sub : Fintype.card {k : Fin (n + 2) // k ≠ j₀} = n + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
        omega
      let e : {k : Fin (n + 2) // k ≠ j₀} ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard_sub
      let F' : Fin (n + 1) → ProbabilityTheory.LinkageTree U := fun m ↦
        if (e.symm m).1 = i₀ then tNew else F (e.symm m).1
      have hTree' : ∀ m, (F' m).IsDendrogram ∧ IsWardHeightTree loc (F' m) := by
        intro m
        dsimp only [F']
        split_ifs
        · exact ⟨htNew_dend, htNew_ward⟩
        · exact hTree (e.symm m).1
      have hDisj' : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (F' m₁).leaves (F' m₂).leaves := by
        intro m₁ m₂ hm
        have hne : (e.symm m₁).1 ≠ (e.symm m₂).1 := fun heq ↦
          hm (e.symm.injective (Subtype.ext heq))
        dsimp only [F']
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [ProbabilityTheory.LinkageTree.leaves_merge]
          exact Finset.disjoint_union_left.mpr
            ⟨hDisj i₀ (e.symm m₂).1 (h1 ▸ hne), hDisj j₀ (e.symm m₂).1 (e.symm m₂).2.symm⟩
        · rw [ProbabilityTheory.LinkageTree.leaves_merge]
          exact Finset.disjoint_union_right.mpr
            ⟨hDisj (e.symm m₁).1 i₀ (h2 ▸ hne), hDisj (e.symm m₁).1 j₀ (e.symm m₁).2⟩
        · exact hDisj (e.symm m₁).1 (e.symm m₂).1 hne
      have hHeight' : ∀ k m₁ m₂, m₁ ≠ m₂ →
          (F' k).nodeHeight ≤ wardDist loc (F' m₁).leaves (F' m₂).leaves := by
        intro k m₁ m₂ hm
        have hk_le : (F' k).nodeHeight ≤ h := by
          dsimp only [F']
          split_ifs
          · simp [tNew]
          · exact hHeight (e.symm k).1 i₀ j₀ hij₀
        have h_le : h ≤ wardDist loc (F' m₁).leaves (F' m₂).leaves := by
          have hne : (e.symm m₁).1 ≠ (e.symm m₂).1 := fun heq ↦
            hm (e.symm.injective (Subtype.ext heq))
          dsimp only [F']
          split_ifs with h1 h2 h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [ProbabilityTheory.LinkageTree.leaves_merge]
            exact wardDist_reducible loc (hDisj i₀ j₀ hij₀) (F i₀).leaves_nonempty
              (F j₀).leaves_nonempty (F (e.symm m₂).1).leaves_nonempty
              (hmin' i₀ (e.symm m₂).1 (h1 ▸ hne)) (hmin' j₀ (e.symm m₂).1 (e.symm m₂).2.symm)
          · rw [ProbabilityTheory.LinkageTree.leaves_merge, wardDist_symm]
            exact wardDist_reducible loc (hDisj i₀ j₀ hij₀) (F i₀).leaves_nonempty
              (F j₀).leaves_nonempty (F (e.symm m₁).1).leaves_nonempty
              (hmin' i₀ (e.symm m₁).1 (Ne.symm (h2 ▸ hne)))
              (hmin' j₀ (e.symm m₁).1 (e.symm m₁).2.symm)
          · exact hmin' (e.symm m₁).1 (e.symm m₂).1 hne
        exact hk_le.trans h_le
      obtain ⟨t, ht_dend, ht_ward, ht_leaves⟩ :=
        exists_ward_dendrogram_forest loc n F' hTree' hDisj' hHeight'
      refine ⟨t, ht_dend, ht_ward, ht_leaves.trans ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, hx⟩
        dsimp only [F'] at hx
        split_ifs at hx
        · rw [ProbabilityTheory.LinkageTree.leaves_merge, Finset.mem_union] at hx
          exact hx.elim (fun h1 ↦ ⟨i₀, h1⟩) (fun h2 ↦ ⟨j₀, h2⟩)
        · exact ⟨(e.symm m).1, hx⟩
      · rintro ⟨k, hx⟩
        by_cases hkj : k = j₀
        · subst hkj
          refine ⟨e ⟨i₀, hij₀⟩, ?_⟩
          dsimp only [F']
          rw [Equiv.symm_apply_apply, ite_eq_left rfl, ProbabilityTheory.LinkageTree.leaves_merge]
          exact Finset.mem_union_right _ hx
        · refine ⟨e ⟨k, hkj⟩, ?_⟩
          dsimp only [F']
          rw [Equiv.symm_apply_apply]
          split_ifs with hki
          · subst hki
            rw [ProbabilityTheory.LinkageTree.leaves_merge]
            exact Finset.mem_union_left _ hx
          · exact hx

/-- Existence of a greedy Ward HAC dendrogram (Proposition 1, Steps 1–3): for any nonempty finite
set `s : Finset U` of planar user locations `loc`, there exists a valid dendrogram `t` with
exact Ward merge heights (`IsWardHeightTree loc t`) and leaf set `s`. -/
theorem exists_ward_dendrogram {U : Type*} [DecidableEq U] (loc : U → EuclideanSpace ℝ (Fin 2))
    {s : Finset U} (hs : s.Nonempty) :
    ∃ t : ProbabilityTheory.LinkageTree U,
      t.IsDendrogram ∧ IsWardHeightTree loc t ∧ t.leaves = s := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
  let eqv : Fin (n + 1) ≃ {u : U // u ∈ s} :=
    (Fin.castOrderIso hn.symm).toEquiv.trans s.equivFin.symm
  let F : Fin (n + 1) → ProbabilityTheory.LinkageTree U := fun i ↦ .leaf (eqv i).1
  obtain ⟨t, ht_dend, ht_ward, ht_leaves⟩ :=
    exists_ward_dendrogram_forest loc n F
      (fun i ↦ ⟨ProbabilityTheory.LinkageTree.isDendrogram_leaf _, isWardHeightTree_leaf loc _⟩)
      (fun i j hij ↦ by
        simp only [F, ProbabilityTheory.LinkageTree.leaves_leaf, Finset.disjoint_singleton]
        intro hval
        exact hij (eqv.injective (Subtype.ext hval)))
      (fun k i j _ ↦ by
        simp only [F, ProbabilityTheory.LinkageTree.nodeHeight_leaf]
        exact wardDist_nonneg loc _ _)
  refine ⟨t, ht_dend, ht_ward, ht_leaves.trans ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F,
    ProbabilityTheory.LinkageTree.leaves_leaf, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; exact (eqv i).2
  · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩

/-- Complete Proposition 1 (`prop:clustering`, Steps 1–5): given planar user locations `loc`,
pilot length `1 ≤ τp`, and a finite orthogonal pilot alphabet `P` with `τp ≤ |P|`, there exist a
Ward HAC dendrogram `t` covering all users and a pilot assignment `pilotOf : U → P` such that
backtracking `hacCutClusters t τp` partitions `Finset.univ` into nonempty clusters of size at most
`τp`, on each of which `pilotOf` is injective. -/
theorem proposition1_ward_hac_pilot_assignment {U P : Type*} [Fintype U] [Nonempty U]
    [DecidableEq U] [Fintype P] (loc : U → EuclideanSpace ℝ (Fin 2)) {τp : ℕ} (hτp : 1 ≤ τp)
    (hP : τp ≤ Fintype.card P) :
    ∃ (t : ProbabilityTheory.LinkageTree U) (pilotOf : U → P),
      t.IsDendrogram ∧ IsWardHeightTree loc t ∧ t.leaves = Finset.univ ∧
        ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
          (fun i : Fin (hacCutClusters t τp).length ↦ (hacCutClusters t τp).get i) ∧
        ∀ C ∈ hacCutClusters t τp, C.Nonempty ∧ C.card ≤ τp ∧ Set.InjOn pilotOf C := by
  obtain ⟨t, ht_dend, ht_ward, ht_leaves⟩ := exists_ward_dendrogram loc (Finset.univ_nonempty (α :=
    U))
  obtain ⟨pilotOf, hpilot⟩ := exists_pilotAssignment_of_hacCutClusters ht_dend hτp hP
  refine ⟨t, pilotOf, ht_dend, ht_ward, ht_leaves, ?_, fun C hC ↦
    ⟨mem_hacCutClusters_nonempty t τp hC, mem_hacCutClusters_card_le t hτp hC, hpilot C hC⟩⟩
  simpa only [ht_leaves] using isClusterPartition_hacCutClusters ht_dend τp

end WardHACConstruction

/-! ### 4. Section IV-A Bisection Search for `μ_r` via Spectral Decomposition -/

section BisectionSearch

variable {B U : Type*} {M : ℕ}

/-- Total transmit power `∑_{u ∈ E r} ‖w_{ru}(μ)‖₂²` at RRH `r` as a function of the scalar power
multiplier `μ` (Section IV-A bisection search). -/
noncomputable def rrhPowerOfMu [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (μ : ℝ) : ℝ :=
  ∑ u ∈ E r, ‖optBeamformer E hHat Θ δ α (fun _ ↦ μ) lam γ β r u‖ ^ 2

/-- Definitional unfolding of `rrhPowerOfMu`. -/
theorem rrhPowerOfMu_def [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (μ : ℝ) :
    rrhPowerOfMu E hHat Θ δ α lam γ β r μ =
      ∑ u ∈ E r, ‖optBeamformer E hHat Θ δ α (fun _ ↦ μ) lam γ β r u‖ ^ 2 := by
  rw [rrhPowerOfMu]

private lemma norm_sq_unitary_mulVec (U : Matrix.unitaryGroup (Fin M) ℂ) (x : Fin M → ℂ) :
    ‖WithLp.toLp 2 ((U : Matrix (Fin M) (Fin M) ℂ) *ᵥ x)‖ ^ 2 = ∑ i : Fin M, ‖x i‖ ^ 2 := by
  have hstar : star ((U : Matrix (Fin M) (Fin M) ℂ) *ᵥ x) ⬝ᵥ
      ((U : Matrix (Fin M) (Fin M) ℂ) *ᵥ x) = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.vecMul_one]
  have hre : ∀ v : Fin M → ℂ, (star v ⬝ᵥ v).re = ∑ i : Fin M, ‖v i‖ ^ 2 := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [WithLp.ofLp_toLp, hre] using congrArg Complex.re hstar

/-- Spectral norm identity for shifted Hermitian inverses: for Hermitian `A` and any shift `μ`
such that `hA.eigenvalues i + μ ≠ 0` for all `i`,
`‖(A + μ I)⁻¹ v‖₂² = ∑ i, |(Uᴴ v)_i|² / (λ_i + μ)²`. -/
theorem norm_sq_inv_add_smul_one_eq_spectral_sum {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) {μ : ℝ} (hμ : ∀ i : Fin M, hA.eigenvalues i + μ ≠ 0) (v : Fin M → ℂ) :
    ‖WithLp.toLp 2 ((A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ v)‖ ^ 2 =
      ∑ i : Fin M,
        ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ v) i‖ ^ 2 /
          (hA.eigenvalues i + μ) ^ 2 := by
  let U : Matrix (Fin M) (Fin M) ℂ := hA.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  let d : Fin M → ℂ := fun i ↦ ((hA.eigenvalues i + μ : ℝ) : ℂ)
  let dInv : Fin M → ℂ := fun i ↦ (((hA.eigenvalues i + μ)⁻¹ : ℝ) : ℂ)
  have hspec : A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hshift : A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) = U * Matrix.diagonal d * Uᴴ := by
    have hdiag : Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) +
        (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j <;> simp [d, hij]
    have h1 : (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        U * ((μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Uᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    calc A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
        = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ +
            U * ((μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Uᴴ := by
          rw [← h1]
          exact congrArg (· + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) hspec
      _ = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) +
            (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Uᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal d * Uᴴ := by rw [hdiag]
  have hinv : (A + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ = U * Matrix.diagonal dInv * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hshift]
    have hdd : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, dInv]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hμ i), Complex.ofReal_one]
      · simp [hij]
    calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal dInv * Uᴴ)
        = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal dInv * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dInv) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdd, Matrix.mul_one, hU_mul]
  rw [hinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, norm_sq_unitary_mulVec hA.eigenvectorUnitary]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  dsimp only [U, dInv]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    div_eq_inv_mul]

private lemma beamformerMatrix_eq_zero_add_smul [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (α : B → U → ℝ) (lam : B → ℝ) (β : B → U → ℂ) (r : B) (u : U) (μ : ℝ) :
    beamformerMatrix E hHat Θ α (fun _ ↦ μ) lam β r u =
      beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u +
        (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [beamformerMatrix_def, beamformerMatrix_def]
  simp only [zero_add, Complex.ofReal_add, add_smul]
  abel

private lemma norm_sq_optBeamformer_eq_spectral [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    (r : B) (u : U) {μ : ℝ}
    (hA : (beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u).IsHermitian)
    (hμ : ∀ i : Fin M, hA.eigenvalues i + μ ≠ 0) :
    ‖optBeamformer E hHat Θ δ α (fun _ ↦ μ) lam γ β r u‖ ^ 2 =
      ∑ i : Fin M,
        ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ
          (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp)) i‖ ^ 2 /
          (hA.eigenvalues i + μ) ^ 2 := by
  rw [optBeamformer_def, ← Matrix.mulVec_smul, beamformerMatrix_eq_zero_add_smul]
  exact norm_sq_inv_add_smul_one_eq_spectral_sum hA hμ _

/-- Continuity of `μ ↦ rrhPowerOfMu ... r μ` on `[0, ∞)` whenever each zero-shift matrix
`beamformerMatrix ... (fun _ ↦ 0) lam β r u` (`u ∈ E r`) is positive definite. -/
theorem continuousOn_rrhPowerOfMu [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ) (r : B)
    (hPD : ∀ u ∈ E r, (beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u).PosDef) :
    ContinuousOn (rrhPowerOfMu E hHat Θ δ α lam γ β r) (Set.Ici (0 : ℝ)) := by
  have hcongr : Set.EqOn (rrhPowerOfMu E hHat Θ δ α lam γ β r)
      (fun μ ↦ ∑ u ∈ (E r).attach, ∑ i : Fin M,
        ‖(((hPD u.1 u.2).isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ
          (((Real.sqrt (δ u.1 * (1 + γ u.1)) : ℂ) * star (β r u.1)) • (hHat r u.1).ofLp)) i‖ ^ 2 /
          ((hPD u.1 u.2).isHermitian.eigenvalues i + μ) ^ 2) (Set.Ici (0 : ℝ)) := by
    intro μ hμ
    rw [rrhPowerOfMu_def, ← Finset.sum_attach (E r)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u.1 (hPD u.1 u.2).isHermitian
      fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u.1 u.2).eigenvalues_pos i) hμ).ne'
  refine ContinuousOn.congr ?_ hcongr
  refine continuousOn_finsetSum _ fun u _ ↦ continuousOn_finsetSum _ fun i _ ↦ ?_
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_const.add continuousOn_id).pow 2) fun μ hμ ↦ ?_
  exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg ((hPD u.1 u.2).eigenvalues_pos i) hμ).ne'

/-- Antitonicity of `μ ↦ rrhPowerOfMu ... r μ` on `[0, ∞)` under positive definiteness of the
zero-shift beamformer matrices. -/
theorem antitoneOn_rrhPowerOfMu [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ) (r : B)
    (hPD : ∀ u ∈ E r, (beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u).PosDef) :
    AntitoneOn (rrhPowerOfMu E hHat Θ δ α lam γ β r) (Set.Ici (0 : ℝ)) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  rw [rrhPowerOfMu_def, rrhPowerOfMu_def]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hA := (hPD u hu).isHermitian
  rw [norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u hA
        (fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u hu).eigenvalues_pos i) hμ₂).ne'),
      norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u hA
        (fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u hu).eigenvalues_pos i) hμ₁).ne')]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos₁ : 0 < hA.eigenvalues i + μ₁ :=
    add_pos_of_pos_of_nonneg ((hPD u hu).eigenvalues_pos i) hμ₁
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos₁ 2)
    (pow_le_pow_left₀ hpos₁.le (by linarith) 2)

/-- Strict antitonicity of `μ ↦ rrhPowerOfMu ... r μ` on `[0, ∞)` when at least one active user
`u ∈ E r` has a nonzero linear-term vector. -/
theorem strictAntiOn_rrhPowerOfMu [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ) (r : B)
    (hPD : ∀ u ∈ E r, (beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u).PosDef)
    (hNZ : ∃ u ∈ E r, ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u ≠ 0) :
    StrictAntiOn (rrhPowerOfMu E hHat Θ δ α lam γ β r) (Set.Ici (0 : ℝ)) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  obtain ⟨u₀, hu₀, hne⟩ := hNZ
  rw [rrhPowerOfMu_def, rrhPowerOfMu_def]
  refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨u₀, hu₀, ?_⟩
  · have hA := (hPD u hu).isHermitian
    rw [norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u hA
          (fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u hu).eigenvalues_pos i) hμ₂).ne'),
        norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u hA
          (fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u hu).eigenvalues_pos i) hμ₁).ne')]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos₁ : 0 < hA.eigenvalues i + μ₁ :=
      add_pos_of_pos_of_nonneg ((hPD u hu).eigenvalues_pos i) hμ₁
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos₁ 2)
      (pow_le_pow_left₀ hpos₁.le (by linarith) 2)
  · have hA := (hPD u₀ hu₀).isHermitian
    rw [norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u₀ hA
          (fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u₀ hu₀).eigenvalues_pos i) hμ₂).ne'),
        norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u₀ hA
          (fun i ↦ (add_pos_of_pos_of_nonneg ((hPD u₀ hu₀).eigenvalues_pos i) hμ₁).ne')]
    let bVec : EuclideanSpace ℂ (Fin M) :=
      ((Real.sqrt (δ u₀ * (1 + γ u₀)) : ℂ) * star (β r u₀)) • hHat r u₀
    have hb_pos : 0 < ∑ i : Fin M,
        ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2 := by
      have hnorm_eq : ∑ i : Fin M,
          ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2 =
            ‖bVec‖ ^ 2 := by
        have h1 := norm_sq_unitary_mulVec (star hA.eigenvectorUnitary) bVec.ofLp
        rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, EuclideanSpace.norm_sq_eq] at h1
        simpa only [WithLp.ofLp_toLp, EuclideanSpace.norm_sq_eq] using h1
      rw [hnorm_eq]
      exact pow_pos (norm_pos_iff.mpr hne) 2
    have hex : ∃ i₀ : Fin M,
        0 < ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i₀‖ ^ 2 := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ i : Fin M,
          ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hpos₁ : 0 < hA.eigenvalues i + μ₁ :=
        add_pos_of_pos_of_nonneg ((hPD u₀ hu₀).eigenvalues_pos i) hμ₁
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos₁ 2)
        (pow_le_pow_left₀ hpos₁.le (by linarith) 2)
    · have hpos₁ : 0 < hA.eigenvalues i₀ + μ₁ :=
        add_pos_of_pos_of_nonneg ((hPD u₀ hu₀).eigenvalues_pos i₀) hμ₁
      have hsq_lt : (hA.eigenvalues i₀ + μ₁) ^ 2 < (hA.eigenvalues i₀ + μ₂) ^ 2 := by
        nlinarith
      exact div_lt_div_of_pos_left hi₀ (pow_pos hpos₁ 2) hsq_lt

/-- Inverse-square power decay bound: for `0 < μ` and PSD zero-shift beamformer matrices,
`rrhPowerOfMu ... r μ ≤ (∑ u ∈ E r, ‖b_{ru}‖₂²) / μ²`. -/
theorem rrhPowerOfMu_le_div_sq [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ) (r : B) {μ : ℝ}
    (hμ : 0 < μ)
    (hPSD : ∀ u ∈ E r, (beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u).PosSemidef) :
    rrhPowerOfMu E hHat Θ δ α lam γ β r μ ≤
      (∑ u ∈ E r, ‖((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u‖ ^ 2) /
        μ ^ 2 := by
  rw [rrhPowerOfMu_def, Finset.sum_div]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hA := (hPSD u hu).isHermitian
  have heig : ∀ i : Fin M, 0 ≤ hA.eigenvalues i := fun i ↦ (hPSD u hu).eigenvalues_nonneg i
  rw [norm_sq_optBeamformer_eq_spectral E hHat Θ δ α lam γ β r u hA
    (fun i ↦ (add_pos_of_nonneg_of_pos (heig i) hμ).ne')]
  let bVec : EuclideanSpace ℂ (Fin M) :=
    ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u
  have hsum_b : ∑ i : Fin M,
      ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2 =
        ‖bVec‖ ^ 2 := by
    have h1 := norm_sq_unitary_mulVec (star hA.eigenvectorUnitary) bVec.ofLp
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, EuclideanSpace.norm_sq_eq] at h1
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [WithLp.ofLp_toLp] using h1
  calc ∑ i : Fin M,
        ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2 /
          (hA.eigenvalues i + μ) ^ 2
      ≤ ∑ i : Fin M,
        ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2 / μ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hμ 2)
          (pow_le_pow_left₀ hμ.le (by linarith [heig i]) 2)
    _ = (∑ i : Fin M,
        ‖((hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ bVec.ofLp) i‖ ^ 2) / μ ^ 2 := by
        rw [Finset.sum_div]
    _ = ‖bVec‖ ^ 2 / μ ^ 2 := by rw [hsum_b]

/-- Existence and uniqueness of the bisection multiplier `μStar ≥ 0` satisfying complementary
slackness for the per-RRH power constraint (Section IV-A). -/
theorem exists_bisection_mu_complementary_slackness [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (δ : U → ℝ) (α : B → U → ℝ) (lam : B → ℝ) (γ : U → ℝ) (β : B → U → ℂ) (r : B) {p : ℝ}
    (hp : 0 < p)
    (hPD : ∀ u ∈ E r, (beamformerMatrix E hHat Θ α (fun _ ↦ 0) lam β r u).PosDef) :
    ∃ μStar : ℝ,
      0 ≤ μStar ∧
        rrhPowerOfMu E hHat Θ δ α lam γ β r μStar ≤ p ∧
        μStar * (rrhPowerOfMu E hHat Θ δ α lam γ β r μStar - p) = 0 ∧
        (p < rrhPowerOfMu E hHat Θ δ α lam γ β r 0 →
          0 < μStar ∧
            rrhPowerOfMu E hHat Θ δ α lam γ β r μStar = p ∧
            μStar ≤ Real.sqrt
              ((∑ u ∈ E r, ‖((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u‖ ^ 2) /
                p) ∧
            ∀ μ' : ℝ, 0 ≤ μ' → rrhPowerOfMu E hHat Θ δ α lam γ β r μ' = p → μ' = μStar) := by
  let f := rrhPowerOfMu E hHat Θ δ α lam γ β r
  by_cases h0 : f 0 ≤ p
  · exact ⟨0, le_rfl, h0, zero_mul _, fun hlt ↦ absurd hlt (not_lt.mpr h0)⟩
  · push Not at h0
    have hNZ : ∃ u ∈ E r, ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u ≠ 0 := by
      by_contra hall
      push Not at hall
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        rw [rrhPowerOfMu_def]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hzero : optBeamformer E hHat Θ δ α (fun _ ↦ 0) lam γ β r u = 0 := by
          apply WithLp.ofLp_injective 2
          rw [optBeamformer_def, ← Matrix.mulVec_smul]
          have hof : (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp) = 0 :=
            by simpa using congrArg WithLp.ofLp (hall u hu)
          change _ *ᵥ (((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp) = 0
          rw [hof, Matrix.mulVec_zero]
        rw [hzero, norm_zero, sq, mul_zero]
      linarith
    obtain ⟨u₀, hu₀, hne₀⟩ := hNZ
    let Bsum : ℝ :=
      ∑ u ∈ E r, ‖((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u‖ ^ 2
    have hBsum_pos : 0 < Bsum :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hne₀) 2)
        (Finset.single_le_sum
          (f := fun u ↦ ‖((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • hHat r u‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hu₀)
    let μHi : ℝ := Real.sqrt (Bsum / p)
    have hμHi_pos : 0 < μHi := Real.sqrt_pos.mpr (div_pos hBsum_pos hp)
    have hfHi : f μHi ≤ p := by
      have hbound := rrhPowerOfMu_le_div_sq E hHat Θ δ α lam γ β r hμHi_pos
        (fun u hu ↦ (hPD u hu).posSemidef)
      have hsq : μHi ^ 2 = Bsum / p := Real.sq_sqrt (div_nonneg hBsum_pos.le hp.le)
      have hdiv : Bsum / μHi ^ 2 = p := by
        rw [hsq]
        field_simp [hBsum_pos.ne', hp.ne']
      exact hbound.trans_eq hdiv
    have hcont : ContinuousOn f (Set.Icc 0 μHi) :=
      (continuousOn_rrhPowerOfMu E hHat Θ δ α lam γ β r hPD).mono fun _ hx ↦ hx.1
    obtain ⟨μStar, hmem, hfStar⟩ := intermediate_value_Icc' hμHi_pos.le hcont ⟨hfHi, h0.le⟩
    have hμStar_pos : 0 < μStar := by
      rcases eq_or_lt_of_le hmem.1 with heq | hlt
      · exfalso; rw [← heq] at hfStar; linarith
      · exact hlt
    have hstrict := strictAntiOn_rrhPowerOfMu E hHat Θ δ α lam γ β r hPD ⟨u₀, hu₀, hne₀⟩
    refine ⟨μStar, hmem.1, hfStar.le, mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr hfStar)),
      fun _ ↦ ⟨hμStar_pos, hfStar, hmem.2, fun μ' hμ' hf' ↦ ?_⟩⟩
    exact hstrict.injOn hμ' hmem.1 (hf'.trans hfStar.symm)

end BisectionSearch

/-! ### 5. Existence of Fixed-Weight BCD Step & Convergent Sequence -/

section BCDExistence

variable {B U : Type*} {M : ℕ}

private lemma continuous_f4Obj [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (γ : U → ℝ) (β : B → U → ℂ) :
    Continuous (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦
      f4Obj E hHat Θ σZSq δ w γ β) := by
  have hcoord : ∀ r u, Continuous (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦ w r u) :=
    fun r u ↦ (continuous_apply u).comp (continuous_apply r)
  have hofLp : ∀ r u, Continuous (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦ (w r u).ofLp) :=
    fun r u ↦ (PiLp.continuous_ofLp 2 (fun _ : Fin M ↦ ℂ)).comp (hcoord r u)
  have hquad : ∀ r u (A : Matrix (Fin M) (Fin M) ℂ),
      Continuous (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦
        Matrix.hermQuadForm A (w r u).ofLp) := by
    intro r u A
    have heq : (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦ Matrix.hermQuadForm A (w r u).ofLp) =
        fun w ↦ Complex.re (∑ i : Fin M, star ((w r u).ofLp i) *
          ∑ j : Fin M, A i j * (w r u).ofLp j) := by
      ext w
      simp [Matrix.hermQuadForm_def, dotProduct, Matrix.mulVec]
    rw [heq]
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ ?_)
    refine (continuous_star.comp ((continuous_apply i).comp (hofLp r u))).mul ?_
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp (hofLp r u))
  have htd : ∀ u, Continuous (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦
      totalDenom E hHat Θ σZSq w u) := by
    intro u
    simp_rw [totalDenom_def]
    exact (continuous_finsetSum _ fun r' _ ↦ continuous_finsetSum _ fun u' _ ↦
      hquad r' u' _).add continuous_const
  simp_rw [f4Obj_def, f3Term_def]
  refine continuous_const.add (continuous_finsetSum _ fun r _ ↦
    continuous_finsetSum _ fun u _ ↦ ?_)
  refine (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
    (continuous_const.mul ((hcoord r u).inner continuous_const))))).sub
    (continuous_const.mul (htd u))

private lemma f4Obj_congr_on_served [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (γ : U → ℝ) (β : B → U → ℂ)
    {w₁ w₂ : B → U → EuclideanSpace ℂ (Fin M)}
    (heq : ∀ r, ∀ u ∈ E r, w₁ r u = w₂ r u) :
    f4Obj E hHat Θ σZSq δ w₁ γ β = f4Obj E hHat Θ σZSq δ w₂ γ β := by
  have htd : ∀ u, totalDenom E hHat Θ σZSq w₁ u = totalDenom E hHat Θ σZSq w₂ u := by
    intro u
    rw [totalDenom_def, totalDenom_def]
    congr 1
    exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun u' hu' ↦ by rw [heq r' u' hu']
  rw [f4Obj_def, f4Obj_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [f3Term_def, f3Term_def]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [heq r u hu, htd u]

private lemma isClosed_feasibleServedSet (E : B → Finset U) (α : B → U → ℝ) (p : ℝ) :
    IsClosed {w : B → U → EuclideanSpace ℂ (Fin M) |
      IsFeasibleP2 E α p w ∧ ∀ r u, u ∉ E r → w r u = 0} := by
  have hcoord : ∀ r u, Continuous (fun w : B → U → EuclideanSpace ℂ (Fin M) ↦ w r u) :=
    fun r u ↦ (continuous_apply u).comp (continuous_apply r)
  have h1 : IsClosed {w : B → U → EuclideanSpace ℂ (Fin M) |
      ∀ r : B, ∑ u ∈ E r, α r u * ‖w r u‖ ^ 2 ≤ (M : ℝ)} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
    exact continuous_finsetSum (E r) fun u _ ↦ continuous_const.mul (((hcoord r u).norm).pow 2)
  have h2 : IsClosed {w : B → U → EuclideanSpace ℂ (Fin M) |
      ∀ r : B, ∑ u ∈ E r, ‖w r u‖ ^ 2 ≤ p} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
    exact continuous_finsetSum (E r) fun u _ ↦ ((hcoord r u).norm).pow 2
  have h3 : IsClosed {w : B → U → EuclideanSpace ℂ (Fin M) |
      ∀ r u, u ∉ E r → w r u = 0} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun r ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hcoord r u) continuous_const
  have hEq : {w : B → U → EuclideanSpace ℂ (Fin M) |
        IsFeasibleP2 E α p w ∧ ∀ r u, u ∉ E r → w r u = 0} =
      ({w | ∀ r : B, ∑ u ∈ E r, α r u * ‖w r u‖ ^ 2 ≤ (M : ℝ)} ∩
        {w | ∀ r : B, ∑ u ∈ E r, ‖w r u‖ ^ 2 ≤ p}) ∩
        {w | ∀ r u, u ∉ E r → w r u = 0} := by
    ext w
    simp [isFeasibleP2_iff]
  rw [hEq]
  exact (h1.inter h2).inter h3

private lemma isBounded_feasibleServedSet [Finite B] [Finite U] (E : B → Finset U)
    (α : B → U → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Bornology.IsBounded {w : B → U → EuclideanSpace ℂ (Fin M) |
      IsFeasibleP2 E α p w ∧ ∀ r u, u ∉ E r → w r u = 0} := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have : Fintype U := Fintype.ofFinite U
  refine (Metric.isBounded_closedBall (x := (0 : B → U → EuclideanSpace ℂ (Fin M)))
    (r := Real.sqrt p)).subset fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg p)]
  intro r
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg p)]
  intro u
  by_cases hu : u ∈ E r
  · have hsq : ‖w r u‖ ^ 2 ≤ p :=
      (Finset.single_le_sum (fun u' _ ↦ sq_nonneg ‖w r u'‖) hu).trans
        (((isFeasibleP2_iff E α p w).mp hw.1).2 r)
    exact (Real.le_sqrt (norm_nonneg _) hp).mpr hsq
  · rw [hw.2 r u hu, norm_zero]
    exact Real.sqrt_nonneg p

private lemma isBCDFixedWeightStep_of_maxOn [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ)
    (wCurr wNext : B → U → EuclideanSpace ℂ (Fin M)) (hwNext : IsFeasibleP2 E α p wNext)
    (hmax : IsMaxOn (fun w ↦ f4Obj E hHat Θ σZSq δ w
      (sinrP2 C E hHat Θ σZSq wCurr)
      (optBeta E hHat Θ σZSq δ wCurr (sinrP2 C E hHat Θ σZSq wCurr)))
      {w | IsFeasibleP2 E α p w ∧ ∀ r u, u ∉ E r → w r u = 0} wNext) :
    IsBCDFixedWeightStep C E hHat Θ σZSq δ α p wCurr wNext := by
  classical
  rw [isBCDFixedWeightStep_iff]
  refine ⟨hwNext, fun w' hw' ↦ ?_⟩
  let γNext := sinrP2 C E hHat Θ σZSq wCurr
  let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
  let wProj : B → U → EuclideanSpace ℂ (Fin M) := fun r u ↦ if u ∈ E r then w' r u else 0
  have hwProj_eq : ∀ r, ∀ u ∈ E r, wProj r u = w' r u := fun r u hu ↦ ite_eq_left hu
  have hwProj_mem : wProj ∈ {w : B → U → EuclideanSpace ℂ (Fin M) |
      IsFeasibleP2 E α p w ∧ ∀ r u, u ∉ E r → w r u = 0} := by
    refine ⟨(isFeasibleP2_iff E α p wProj).mpr ⟨fun r ↦ ?_, fun r ↦ ?_⟩,
      fun r u hu ↦ ite_eq_right hu⟩
    · have hs : ∑ u ∈ E r, α r u * ‖wProj r u‖ ^ 2 = ∑ u ∈ E r, α r u * ‖w' r u‖ ^ 2 :=
        Finset.sum_congr rfl fun u hu ↦ by rw [hwProj_eq r u hu]
      rw [hs]
      exact ((isFeasibleP2_iff E α p w').mp hw').1 r
    · have hs : ∑ u ∈ E r, ‖wProj r u‖ ^ 2 = ∑ u ∈ E r, ‖w' r u‖ ^ 2 :=
        Finset.sum_congr rfl fun u hu ↦ by rw [hwProj_eq r u hu]
      rw [hs]
      exact ((isFeasibleP2_iff E α p w').mp hw').2 r
  calc f4Obj E hHat Θ σZSq δ w' γNext βNext
      = f4Obj E hHat Θ σZSq δ wProj γNext βNext :=
        (f4Obj_congr_on_served E hHat Θ σZSq δ γNext βNext hwProj_eq).symm
    _ ≤ f4Obj E hHat Θ σZSq δ wNext γNext βNext := hmax hwProj_mem

/-- Existence of a fixed-weight BCD update step (Algorithm 1): for any nonnegative power budget
`0 ≤ p` and current beamformer `wCurr`, there exists a `(P2)`-feasible beamformer `wNext`
maximizing `f4Obj` at `(γNext, βNext)`. -/
theorem exists_isBCDFixedWeightStep [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (wCurr : B → U → EuclideanSpace ℂ (Fin M)) :
    ∃ wNext, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p wCurr wNext := by
  let S : Set (B → U → EuclideanSpace ℂ (Fin M)) :=
    {w | IsFeasibleP2 E α p w ∧ ∀ r u, u ∉ E r → w r u = 0}
  have h0S : (0 : B → U → EuclideanSpace ℂ (Fin M)) ∈ S := by
    refine ⟨(isFeasibleP2_iff E α p 0).mpr ⟨fun r ↦ ?_, fun r ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
    · simp
    · simpa using hp
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleServedSet E α p)
      (isBounded_feasibleServedSet E α hp)
  let γNext := sinrP2 C E hHat Θ σZSq wCurr
  let βNext := optBeta E hHat Θ σZSq δ wCurr γNext
  obtain ⟨wNext, hwNextS, hwNextMax⟩ := hS_compact.exists_isMaxOn ⟨0, h0S⟩
    (continuous_f4Obj E hHat Θ σZSq δ γNext βNext).continuousOn
  exact ⟨wNext, isBCDFixedWeightStep_of_maxOn C E hHat Θ σZSq δ α p wCurr wNext
    hwNextS.1 hwNextMax⟩

/-- Existence of a monotone convergent fixed-weight BCD sequence (Algorithm 1) starting from any
feasible initial beamformer `w0`. -/
theorem exists_convergent_bcdSeq [Fintype B] [Fintype U] [DecidableEq U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w0 : B → U → EuclideanSpace ℂ (Fin M)) (hw0 : IsFeasibleP2 E α p w0) :
    ∃ wSeq : ℕ → B → U → EuclideanSpace ℂ (Fin M),
      wSeq 0 = w0 ∧
        (∀ i : ℕ, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p (wSeq i) (wSeq (i + 1))) ∧
        Monotone (fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) ∧
        Filter.Tendsto (fun i ↦ wsrP2 C E hHat Θ σZSq δ (wSeq i)) Filter.atTop
          (𝓝 (⨆ i, wsrP2 C E hHat Θ σZSq δ (wSeq i))) := by
  let step : (B → U → EuclideanSpace ℂ (Fin M)) → B → U → EuclideanSpace ℂ (Fin M) :=
    fun wCurr ↦ Classical.choose (exists_isBCDFixedWeightStep C E hHat Θ σZSq δ α hp wCurr)
  let wSeq : ℕ → B → U → EuclideanSpace ℂ (Fin M) := Nat.rec w0 fun _ wCurr ↦ step wCurr
  have hstep : ∀ i : ℕ, IsBCDFixedWeightStep C E hHat Θ σZSq δ α p (wSeq i) (wSeq (i + 1)) :=
    fun i ↦ Classical.choose_spec (exists_isBCDFixedWeightStep C E hHat Θ σZSq δ α hp (wSeq i))
  have hconv := tendsto_wsrP2_of_bcdSeq C E hCE hHat Θ hΘ hσ hδ α hp wSeq hw0 hstep
  exact ⟨wSeq, rfl, hstep, hconv.1, hconv.2.2⟩

end BCDExistence

/-! ### 6. Section IV-B Complexity Counting & Repaired Bound -/

section ComplexityBounds

/-- Bipartite double-counting identity: under `u ∈ E r ↔ r ∈ C u`, the total number of served-user
assignments across all RRHs equals the total serving-cluster size across all users. -/
theorem sum_card_servedUsers_eq_sum_card_servingCluster {B U : Type*} [Fintype B] [Fintype U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u) :
    ∑ r : B, (E r).card = ∑ u : U, (C u).card := by
  classical
  calc ∑ r : B, (E r).card
      = ∑ r : B, ∑ u : U, if u ∈ E r then 1 else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by simp
    _ = ∑ u : U, ∑ r : B, if r ∈ C u then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ by simp [hCE r u]
    _ = ∑ u : U, (C u).card :=
        Finset.sum_congr rfl fun u _ ↦ by simp

/-- Scheduled-user cardinality cap `|U_s| ≤ M * |B|` (Section IV-B): under `(P1)` feasibility,
every user scheduled by at least one RRH contributes `1` to `∑_r ∑_{u ∈ E r} s_{ru} ≤ M |B|`. -/
theorem card_scheduledUsers_le_mul {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U) {p : ℝ}
    {s : B → U → ℝ} {w : B → U → EuclideanSpace ℂ (Fin M)} (hf : IsFeasibleP1 E p s w)
    (Us : Finset U) (hUs : ∀ u ∈ Us, ∃ r : B, u ∈ E r ∧ s r u = 1) :
    (Us.card : ℝ) ≤ (M : ℝ) * (Fintype.card B : ℝ) := by
  classical
  rw [isFeasibleP1_iff] at hf
  have hs_nn : ∀ r : B, ∀ u ∈ E r, 0 ≤ s r u := fun r u hu ↦
    (hf.2.2 r u hu).elim (fun h0 ↦ by linarith) (fun h1 ↦ by linarith)
  calc (Us.card : ℝ)
      = ∑ _u ∈ Us, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ Us, ∑ r : B, if u ∈ E r then s r u else 0 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨r₀, hr₀, hs₀⟩ := hUs u hu
        have hterm_nn : ∀ r ∈ (Finset.univ : Finset B), 0 ≤ if u ∈ E r then s r u else 0 := by
          intro r _
          split_ifs with hmem
          · exact hs_nn r u hmem
          · exact le_rfl
        have hle := Finset.single_le_sum hterm_nn (Finset.mem_univ r₀)
        simpa [hr₀, hs₀] using hle
    _ = ∑ r : B, ∑ u ∈ Us, if u ∈ E r then s r u else 0 := Finset.sum_comm
    _ = ∑ r : B, ∑ u ∈ Us ∩ E r, s r u := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    _ ≤ ∑ r : B, ∑ u ∈ E r, s r u :=
        Finset.sum_le_sum fun r _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun u hu _ ↦ hs_nn r u hu
    _ ≤ ∑ _r : B, (M : ℝ) := Finset.sum_le_sum fun r _ ↦ hf.1 r
    _ = (M : ℝ) * (Fintype.card B : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Repaired WMMSE complexity upper bound (Section IV-B): under `(P1)` feasibility and the
scheduled-user cap `|U_s| ≤ M |B|`, substituting into `|U_s|^2 M^2 + |U_s| M^3 + |U| C_avg`
(where `|U| C_avg = ∑ u, |C u|`) yields `M^4 |B|^2 + M^4 |B| + ∑ u, |C u|` (repairing the
printed `M^3 |B|^2` leading exponent in `main.tex:821`). -/
theorem wmmse_complexity_repaired_bound {B U : Type*} [Fintype B] [Fintype U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) {p : ℝ} {s : B → U → ℝ}
    {w : B → U → EuclideanSpace ℂ (Fin M)} (hf : IsFeasibleP1 E p s w)
    (Us : Finset U) (hUs : ∀ u ∈ Us, ∃ r : B, u ∈ E r ∧ s r u = 1) :
    (Us.card : ℝ) ^ 2 * (M : ℝ) ^ 2 + (Us.card : ℝ) * (M : ℝ) ^ 3 +
        (∑ u : U, ((C u).card : ℝ)) ≤
      (M : ℝ) ^ 4 * (Fintype.card B : ℝ) ^ 2 + (M : ℝ) ^ 4 * (Fintype.card B : ℝ) +
        (∑ u : U, ((C u).card : ℝ)) := by
  have hle : (Us.card : ℝ) ≤ (M : ℝ) * (Fintype.card B : ℝ) :=
    card_scheduledUsers_le_mul E hf Us hUs
  have hus : (0 : ℝ) ≤ (Us.card : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have h1 : (Us.card : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 * (Fintype.card B : ℝ) ^ 2 := by
    calc (Us.card : ℝ) ^ 2 * (M : ℝ) ^ 2
        ≤ ((M : ℝ) * (Fintype.card B : ℝ)) ^ 2 * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hus hle 2) (sq_nonneg _)
      _ = (M : ℝ) ^ 4 * (Fintype.card B : ℝ) ^ 2 := by ring
  have h2 : (Us.card : ℝ) * (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 * (Fintype.card B : ℝ) := by
    calc (Us.card : ℝ) * (M : ℝ) ^ 3
        ≤ ((M : ℝ) * (Fintype.card B : ℝ)) * (M : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg hM 3)
      _ = (M : ℝ) ^ 4 * (Fintype.card B : ℝ) := by ring
  linarith

end ComplexityBounds

end Papers.arxiv_2102_02968
