module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01624.SinglePhaseBaseline

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset

/-!
# D2D-Aided Multi-Antenna Multicasting with Perfect CSIT (`arXiv:2102.01624v1`)

Alternating rate-covariance optimization for two-phase D2D-aided multi-antenna multicasting
under perfect channel state information at the transmitter (CSIT), formalized under standard
Lean axioms:

1. **Deterministic decoding indicators and reliability metrics**:
   `Papers.«arxiv-2102.01624».perfZ1`, `Papers.«arxiv-2102.01624».perfZ2`,
   `Papers.«arxiv-2102.01624».perfZ2_eq_ite_sum_perfZ1`,
   `Papers.«arxiv-2102.01624».perfAvgSuccessProbWith`,
   `Papers.«arxiv-2102.01624».perfAvgSuccessProb`,
   `Papers.«arxiv-2102.01624».perfAvgSuccessProb_eq_card_decoded`,
   `Papers.«arxiv-2102.01624».perfAvgSuccessProb_mem_Icc`, and
   `Papers.«arxiv-2102.01624».perfJointBinaryProd_eq_one_iff`.
2. **Exact threshold-rate attainment and bisection bounds**:
   `Papers.«arxiv-2102.01624».perfMaxRate`,
   `Papers.«arxiv-2102.01624».perfMaxRate_le_sup_phaseOneRate`,
   `Papers.«arxiv-2102.01624».perfAvgSuccessProbWith_perfMaxRate_ge`,
   `Papers.«arxiv-2102.01624».perfAvgSuccessProb_perfMaxRate_ge`, and
   `Papers.«arxiv-2102.01624».avgMulticastRate_eq_halfDuplexRate_perfMaxRate`.
3. **Iterative D2D-MAM alternating optimization and convergence**:
   `Papers.«arxiv-2102.01624».d2dMamStep`, `Papers.«arxiv-2102.01624».d2dMamState`,
   `Papers.«arxiv-2102.01624».d2dMamCov`, `Papers.«arxiv-2102.01624».d2dMamRate`,
   `Papers.«arxiv-2102.01624».subsetMinQuadForm_d2dMamCov_ge`,
   `Papers.«arxiv-2102.01624».MonotonePhaseTwo`,
   `Papers.«arxiv-2102.01624».monotonePhaseTwo_phaseTwoPowerRate`,
   `Papers.«arxiv-2102.01624».monotonePhaseTwo_phaseTwoRate_of_nonneg_re`,
   `Papers.«arxiv-2102.01624».d2dMamRate_mono`,
   `Papers.«arxiv-2102.01624».d2dMamRate_mem_bisection_Icc`,
   `Papers.«arxiv-2102.01624».exists_d2dMam_converges`,
   `Papers.«arxiv-2102.01624».d2dMam_isAlternatingOpt`,
   `Papers.«arxiv-2102.01624».d2dMamState_fixed_isAlternatingOpt`,
   `Papers.«arxiv-2102.01624».d2dMam_isLocalMax_of_phaseOne_ne`, and
   `Papers.«arxiv-2102.01624».exists_perfectCSIT_localMax_witness`.

## Source correspondence

- Section 3 introduction (`\label{sec:perfCSI}`, `\eqref{eq:Zk1}`–`\eqref{eq:Zk2}`, lines
  296–304): `perfZ1`, `perfZ2`, `sum_perfZ1_mul_eq_sum_decodedSet`,
  `perfZ2_eq_ite_sum_perfZ1`, `perfAvgSuccessProbWith`, `perfAvgSuccessProb`,
  `perfAvgSuccessProb_eq_card_decoded`, `perfAvgSuccessProb_mem_Icc`,
  `perfJointBinaryProd_eq_ite`, `perfJointBinaryProd_eq_one_iff`,
  `perfJointBinaryProd_eq_zero_iff`.
- Section 3.2 (`\label{subsec:D2D-MAM}`, Algorithm 1 `\label{alg:A1}`, Steps `(S.1)`–`(S.4)`):
  `perfMaxRate`, `perfMaxRate_le_sup_phaseOneRate`, `perfAvgSuccessProbWith_perfMaxRate_ge`,
  `avgMulticastRate_eq_halfDuplexRate_perfMaxRate`, `d2dMamStep`, `d2dMamState`, `d2dMamCov`,
  `d2dMamRate`, `d2dMamState_nonempty`, `isTransmitCov_d2dMamCov`,
  `multicastCapacity_le_d2dMamRate_one`.
- Section 3.2 (Theorem 1 `\label{thm:alg1}`, `\eqref{eq:Sigma_n}`–`\eqref{eq:r_n3}`, and
  bisection interval (393)): `subsetMinQuadForm_d2dMamCov_ge`,
  `logb_subsetMinQuadForm_d2dMamCov_ge`, `d2dMamRate_le_logb_subsetMinQuadForm`,
  `d2dMamState_subset_decodedSet_succ`, `MonotonePhaseTwo`,
  `monotonePhaseTwo_phaseTwoPowerRate`, `monotonePhaseTwo_phaseTwoRate_of_nonneg_re`,
  `d2dMamRate_le_succ`, `d2dMamRate_mono`, `d2dMamRate_mem_bisection_Icc`,
  `exists_d2dMam_converges`, `d2dMamRate_eq_of_d2dMamState_eq`, `d2dMam_isAlternatingOpt`,
  `d2dMamState_fixed_isAlternatingOpt`, `perfMaxRate_local_max_of_phaseOne_ne`,
  `d2dMam_isLocalMax_of_phaseOne_ne`, `exists_perfectCSIT_localMax_witness`.

## Source discrepancies

- In Step `(S.2)` of Algorithm 1 (`\label{alg:A1}`), the rate-maximization subproblem is
  formalized with the inequality reliability constraint
  $\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}^{(n)}) \ge 1 - \epsilon$ stated in the
  Section 3.2 text (line 342) and `\eqref{eq:Problem}`, because for finite $K$ the
  deterministic average success probability takes values in $\{m / K : m \le K\}$.
- Theorem 1 (`\label{thm:alg1}`) is formalized with explicit Phase-2 relay monotonicity
  (`MonotonePhaseTwo`) for rate monotonicity and finite-step termination, and with strict
  Phase-1 threshold separation (`∀ k, phaseOneRate ξ₀ (h k) Γ* ≠ r*`) for Euclidean/Frobenius
  local optimality; accompanying counterexamples when either hypothesis is omitted are proved
  in `Papers/arxiv-2102.01624/ErrataAlgorithm.lean`.
-/

public section

open Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
  Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2102_01624

private lemma subsetMinQuadForm_le {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {U : Finset (Fin K)} (hU : U.Nonempty) (Γ : Matrix.HermFrobenius (Fin M))
    {k : Fin K} (hk : k ∈ U) :
    subsetMinQuadForm h U hU Γ ≤ quadForm Γ (h k) := by
  rw [subsetMinQuadForm_def]
  exact Finset.inf'_le (fun j ↦ quadForm Γ (h j)) hk

/-! ### 1. Deterministic Decoding Indicators and Perfect-CSIT Reliability Metrics -/

section DecodingIndicators

/-- Binary indicator $z_{k,1}(r, \mathbf{\Gamma}) \in \{0, 1\}$ equal to `1` when UE `k`
achieves first-phase rate at least `r`, and `0` otherwise. -/
noncomputable def perfZ1 {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) : ℝ :=
  if r ≤ phaseOneRate ξ₀ (h k) Γ then 1 else 0

/-- Definitional unfolding of `perfZ1`. -/
theorem perfZ1_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) :
    perfZ1 ξ₀ h r Γ k = if r ≤ phaseOneRate ξ₀ (h k) Γ then 1 else 0 := by rfl

/-- Each `perfZ1` indicator lies in `[0, 1]`. -/
theorem perfZ1_mem_Icc {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) :
    perfZ1 ξ₀ h r Γ k ∈ Icc 0 1 := by
  rw [perfZ1_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- Binary indicator $z_{k,2}(r, \mathbf{\Gamma}) \in \{0, 1\}$ equal to `1` when UE `k`
achieves second-phase coherent D2D rate at least `r` from `decodedSet ξ₀ h r Γ`, and `0`
otherwise. -/
noncomputable def perfZ2 {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ) (r : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) : ℝ :=
  if r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k then 1 else 0

/-- Definitional unfolding of `perfZ2`. -/
theorem perfZ2_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ) (r : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) :
    perfZ2 ξ₀ h ξ hd2d r Γ k =
      if r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k then 1 else 0 := by rfl

/-- Each `perfZ2` indicator lies in `[0, 1]`. -/
theorem perfZ2_mem_Icc {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ) (r : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) :
    perfZ2 ξ₀ h ξ hd2d r Γ k ∈ Icc 0 1 := by
  rw [perfZ2_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- Equivalence between summing D2D relay signals over `Finset.univ.erase k` weighted by
`perfZ1` and summing over `(decodedSet ξ₀ h r Γ).erase k`. -/
theorem sum_perfZ1_mul_eq_sum_decodedSet {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) :
    ∑ j ∈ Finset.univ.erase k,
        (perfZ1 ξ₀ h r Γ j : ℂ) * (Real.sqrt (ξ j) : ℂ) * hd2d j k =
      ∑ j ∈ (decodedSet ξ₀ h r Γ).erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k := by
  rw [← Finset.sum_subset (Finset.erase_subset_erase k (Finset.subset_univ _))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_dec := (mem_decodedSet_iff ξ₀ h r Γ j).mp (Finset.mem_of_mem_erase hj)
    simp [perfZ1_def, hj_dec]
  · intro j hj_univ hj_not
    have hj_ndec : ¬ r ≤ phaseOneRate ξ₀ (h j) Γ := fun hle ↦
      hj_not (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hj_univ).1, (mem_decodedSet_iff ξ₀ h r Γ j).mpr hle⟩)
    simp [perfZ1_def, hj_ndec]

/-- Indicator-sum representation of `perfZ2` via `perfZ1`-weighted coherent relay combining
over `Finset.univ.erase k`. -/
theorem perfZ2_eq_ite_sum_perfZ1 {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) (k : Fin K) :
    perfZ2 ξ₀ h ξ hd2d r Γ k =
      if r ≤ Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
        (perfZ1 ξ₀ h r Γ j : ℂ) * (Real.sqrt (ξ j) : ℂ) * hd2d j k‖ ^ 2)
      then 1 else 0 := by
  rw [perfZ2_def, phaseTwoRate_def, sum_perfZ1_mul_eq_sum_decodedSet]

/-- Parameterized deterministic two-phase average success probability for an arbitrary
second-phase rate functional `r2 : Finset (Fin K) → Fin K → ℝ`. -/
noncomputable def perfAvgSuccessProbWith {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  avgSuccessProb K (perfZ1 ξ₀ h r Γ)
    (fun k ↦ if r ≤ r2 (decodedSet ξ₀ h r Γ) k then 1 else 0)

/-- Definitional unfolding of `perfAvgSuccessProbWith`. -/
theorem perfAvgSuccessProbWith_def {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProbWith ξ₀ h r2 r Γ =
      avgSuccessProb K (perfZ1 ξ₀ h r Γ)
        (fun k ↦ if r ≤ r2 (decodedSet ξ₀ h r Γ) k then 1 else 0) := by rfl

/-- Deterministic two-phase average success probability
$\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma})$ under coherent second-phase combining
`phaseTwoRate ξ hd2d`. -/
noncomputable def perfAvgSuccessProb {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  avgSuccessProb K (perfZ1 ξ₀ h r Γ) (perfZ2 ξ₀ h ξ hd2d r Γ)

/-- Definitional unfolding of `perfAvgSuccessProb`. -/
theorem perfAvgSuccessProb_def {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProb ξ₀ h ξ hd2d r Γ =
      avgSuccessProb K (perfZ1 ξ₀ h r Γ) (perfZ2 ξ₀ h ξ hd2d r Γ) := by rfl

/-- Specialization of `perfAvgSuccessProbWith` to coherent `phaseTwoRate ξ hd2d`. -/
theorem perfAvgSuccessProb_eq_with {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProb ξ₀ h ξ hd2d r Γ =
      perfAvgSuccessProbWith ξ₀ h (phaseTwoRate ξ hd2d) r Γ := by rfl

private lemma binary_two_phase_combine (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) +
        (1 - if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) =
      if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Cardinality formula for `perfAvgSuccessProbWith` when `0 < K`: the fraction of UEs
decoding in either the first or second phase. -/
theorem perfAvgSuccessProbWith_eq_card_decoded {M K : ℕ} (hK : 0 < K) (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProbWith ξ₀ h r2 r Γ =
      (1 / (K : ℝ)) *
        ((Finset.univ.filter fun k ↦
          r ≤ phaseOneRate ξ₀ (h k) Γ ∨ r ≤ r2 (decodedSet ξ₀ h r Γ) k).card : ℝ) := by
  classical
  rw [perfAvgSuccessProbWith_def, avgSuccessProb_def, ite_eq_right hK.ne']
  congr 1
  have hterm (k : Fin K) :
      perfZ1 ξ₀ h r Γ k +
          (1 - perfZ1 ξ₀ h r Γ k) * (if r ≤ r2 (decodedSet ξ₀ h r Γ) k then 1 else 0) =
        if r ≤ phaseOneRate ξ₀ (h k) Γ ∨ r ≤ r2 (decodedSet ξ₀ h r Γ) k then 1 else 0 := by
    rw [perfZ1_def]
    convert binary_two_phase_combine (r ≤ phaseOneRate ξ₀ (h k) Γ)
      (r ≤ r2 (decodedSet ξ₀ h r Γ) k)
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-- `perfAvgSuccessProbWith` always lies in `[0, 1]`. -/
theorem perfAvgSuccessProbWith_mem_Icc {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProbWith ξ₀ h r2 r Γ ∈ Icc 0 1 := by
  rw [perfAvgSuccessProbWith_def]
  refine avgSuccessProb_mem_Icc K (perfZ1_mem_Icc ξ₀ h r Γ) fun k ↦ ?_
  split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- Cardinality formula for `perfAvgSuccessProb` when `0 < K`. -/
theorem perfAvgSuccessProb_eq_card_decoded {M K : ℕ} (hK : 0 < K) (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProb ξ₀ h ξ hd2d r Γ =
      (1 / (K : ℝ)) *
        ((Finset.univ.filter fun k ↦
          r ≤ phaseOneRate ξ₀ (h k) Γ ∨
            r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k).card : ℝ) :=
  perfAvgSuccessProbWith_eq_card_decoded hK ξ₀ h (phaseTwoRate ξ hd2d) r Γ

/-- `perfAvgSuccessProb` always lies in `[0, 1]`. -/
theorem perfAvgSuccessProb_mem_Icc {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfAvgSuccessProb ξ₀ h ξ hd2d r Γ ∈ Icc 0 1 :=
  perfAvgSuccessProbWith_mem_Icc ξ₀ h (phaseTwoRate ξ hd2d) r Γ

/-- Under perfect CSIT, the joint binary success product over all UEs equals `1` if every UE
decodes in at least one of the two phases, and `0` otherwise. -/
theorem perfJointBinaryProd_eq_ite {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    (∏ k : Fin K,
        (perfZ1 ξ₀ h r Γ k + (1 - perfZ1 ξ₀ h r Γ k) * perfZ2 ξ₀ h ξ hd2d r Γ k)) =
      if ∀ k : Fin K, r ≤ phaseOneRate ξ₀ (h k) Γ ∨
        r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k then 1 else 0 := by
  classical
  have hterm (k : Fin K) :
      perfZ1 ξ₀ h r Γ k + (1 - perfZ1 ξ₀ h r Γ k) * perfZ2 ξ₀ h ξ hd2d r Γ k =
        if r ≤ phaseOneRate ξ₀ (h k) Γ ∨
          r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k then 1 else 0 := by
    rw [perfZ1_def, perfZ2_def]
    convert binary_two_phase_combine (r ≤ phaseOneRate ξ₀ (h k) Γ)
      (r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k)
  simp_rw [hterm]
  split_ifs with hall
  · exact Finset.prod_eq_one fun k _ ↦ by simp [hall k]
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    have hnot : ¬ (r ≤ phaseOneRate ξ₀ (h k₀) Γ ∨
        r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k₀) := by push Not; exact hk₀
    simp [hnot]

/-- The deterministic joint binary success product equals `1` if and only if every UE decodes
in the first or second phase. -/
theorem perfJointBinaryProd_eq_one_iff {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    (∏ k : Fin K,
        (perfZ1 ξ₀ h r Γ k + (1 - perfZ1 ξ₀ h r Γ k) * perfZ2 ξ₀ h ξ hd2d r Γ k)) = 1 ↔
      ∀ k : Fin K, r ≤ phaseOneRate ξ₀ (h k) Γ ∨
        r ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k := by
  rw [perfJointBinaryProd_eq_ite]; split_ifs with hall <;> simp [hall]

/-- The deterministic joint binary success product collapses to `0` if and only if at least
one UE fails to decode in both phases. -/
theorem perfJointBinaryProd_eq_zero_iff {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    (∏ k : Fin K,
        (perfZ1 ξ₀ h r Γ k + (1 - perfZ1 ξ₀ h r Γ k) * perfZ2 ξ₀ h ξ hd2d r Γ k)) = 0 ↔
      ∃ k : Fin K, phaseOneRate ξ₀ (h k) Γ < r ∧
        phaseTwoRate ξ hd2d (decodedSet ξ₀ h r Γ) k < r := by
  rw [perfJointBinaryProd_eq_ite]
  split_ifs with hall
  · refine ⟨by norm_num, fun ⟨k, hk1, hk2⟩ ↦ ?_⟩
    rcases hall k with h1 | h2 <;> linarith
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    push Not at hall; exact hall

/-- Coherent `phaseTwoRate` vanishes when the relay set is empty. -/
@[simp] theorem phaseTwoRate_empty {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (k : Fin K) : phaseTwoRate ξ hd2d ∅ k = 0 := by
  simp [phaseTwoRate_def]

/-- Non-coherent `phaseTwoPowerRate` vanishes when the relay set is empty. -/
@[simp] theorem phaseTwoPowerRate_empty {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (k : Fin K) : phaseTwoPowerRate ξ hd2d ∅ k = 0 := by
  simp [phaseTwoPowerRate_def]

end DecodingIndicators

/-! ### 2. Exact Threshold-Rate Attainment and Bisection Upper Bound -/

section RateMaximization

/-- Maximum multicast rate $r \ge 0$ satisfying the two-phase average reliability constraint
$\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}) \ge 1 - \epsilon$ at fixed covariance `Γ`. -/
noncomputable def perfMaxRate {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ}

/-- Definitional unfolding of `perfMaxRate`. -/
theorem perfMaxRate_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    perfMaxRate ξ₀ h r2 ε Γ =
      sSup {r : ℝ | 0 ≤ r ∧ 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ} := by rfl

/-- At rate `r = 0`, every UE decodes in the first phase whenever `0 ≤ ξ₀` and `Γ` is PSD. -/
theorem decodedSet_zero_of_posSemidef {M K : ℕ} {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : Γ.toMatrix.PosSemidef) :
    decodedSet ξ₀ h 0 Γ = Finset.univ := by
  ext k; simp [mem_decodedSet_iff, phaseOneRate_nonneg hξ₀ (h k) hΓ]

/-- At rate `r = 0`, `perfAvgSuccessProbWith` equals `1` whenever `0 < K`, `0 ≤ ξ₀`, and `Γ`
is positive semidefinite. -/
theorem perfAvgSuccessProbWith_zero {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) :
    perfAvgSuccessProbWith ξ₀ h r2 0 Γ = 1 := by
  rw [perfAvgSuccessProbWith_eq_card_decoded hK]
  have hfilt : (Finset.univ.filter fun k ↦
      0 ≤ phaseOneRate ξ₀ (h k) Γ ∨ 0 ≤ r2 (decodedSet ξ₀ h 0 Γ) k) = Finset.univ := by
    ext k; simp [phaseOneRate_nonneg hξ₀ (h k) hΓ]
  rw [hfilt, Finset.card_fin, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')]

private lemma le_sup_phaseOneRate_of_feasible {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₁ : ε < 1)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef)
    {r : ℝ} (hr_feas : 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ) :
    r ≤ (Finset.univ : Finset (Fin K)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
      (fun k ↦ phaseOneRate ξ₀ (h k) Γ) := by
  let hU : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  by_contra! hgt
  have hsup_nn : 0 ≤ (Finset.univ : Finset (Fin K)).sup' hU (fun k ↦ phaseOneRate ξ₀ (h k) Γ) :=
    (phaseOneRate_nonneg hξ₀ (h ⟨0, hK⟩) hΓ).trans
      (Finset.le_sup' (fun k ↦ phaseOneRate ξ₀ (h k) Γ) (Finset.mem_univ ⟨0, hK⟩))
  have hr_pos : 0 < r := lt_of_le_of_lt hsup_nn hgt
  have hdec_empty : decodedSet ξ₀ h r Γ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk; rw [mem_decodedSet_iff] at hk
    linarith [Finset.le_sup' (fun j ↦ phaseOneRate ξ₀ (h j) Γ) (Finset.mem_univ k)]
  have hprob_zero : perfAvgSuccessProbWith ξ₀ h r2 r Γ = 0 := by
    rw [perfAvgSuccessProbWith_eq_card_decoded hK, hdec_empty]
    have hfilt_empty : (Finset.univ.filter fun k ↦
        r ≤ phaseOneRate ξ₀ (h k) Γ ∨ r ≤ r2 ∅ k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with h1 | h2
      · linarith [Finset.le_sup' (fun j ↦ phaseOneRate ξ₀ (h j) Γ) (Finset.mem_univ k)]
      · rw [hr2_empty k] at h2; linarith
    simp [hfilt_empty]
  linarith

/-- Any rate `r ≥ 0` satisfying `1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ` is bounded above
by `perfMaxRate ξ₀ h r2 ε Γ`. -/
theorem le_perfMaxRate {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₁ : ε < 1)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr_feas : 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ) :
    r ≤ perfMaxRate ξ₀ h r2 ε Γ := by
  rw [perfMaxRate_def]
  refine le_csSup ⟨(Finset.univ : Finset (Fin K)).sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ phaseOneRate ξ₀ (h k) Γ), ?_⟩
    ⟨hr₀, hr_feas⟩
  rintro r' ⟨_, hr'_feas⟩
  exact le_sup_phaseOneRate_of_feasible hK hξ₀ h hr2_empty hε₁ hΓ hr'_feas

/-- Upper bound on `perfMaxRate`: at least one UE must decode in the first phase whenever
`ε < 1` and `r2 ∅ = 0`, bounding `perfMaxRate` by the maximum first-phase rate across UEs. -/
theorem perfMaxRate_le_sup_phaseOneRate {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) :
    perfMaxRate ξ₀ h r2 ε Γ ≤
      (Finset.univ : Finset (Fin K)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        (fun k ↦ phaseOneRate ξ₀ (h k) Γ) := by
  rw [perfMaxRate_def]
  refine csSup_le ⟨0, le_rfl, ?_⟩ fun r ⟨_, hr_feas⟩ ↦
    le_sup_phaseOneRate_of_feasible hK hξ₀ h hr2_empty hε₁ hΓ hr_feas
  rw [perfAvgSuccessProbWith_zero hK hξ₀ h r2 hΓ]; linarith

/-- Exact attainment of the supremum in `perfMaxRate` without assuming Phase-2 relay
monotonicity: for any `r2` with `r2 ∅ = 0` and any `0 ≤ ε < 1`, `perfMaxRate` is nonnegative
and satisfies `1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 (perfMaxRate ...) Γ`. -/
theorem perfAvgSuccessProbWith_perfMaxRate_ge {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) :
    0 ≤ perfMaxRate ξ₀ h r2 ε Γ ∧
      1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 (perfMaxRate ξ₀ h r2 ε Γ) Γ := by
  classical
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ}
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨le_rfl, by rw [perfAvgSuccessProbWith_zero hK hξ₀ h r2 hΓ]; linarith⟩
  let C : Finset ℝ :=
    ({0} ∪ Finset.univ.image (fun k ↦ phaseOneRate ξ₀ (h k) Γ)) ∪
      (Finset.univ.powerset ×ˢ (Finset.univ : Finset (Fin K))).image (fun p ↦ r2 p.1 p.2)
  have h0_C : (0 : ℝ) ∈ C := by simp [C]
  have hdom : ∀ r ∈ S, ∃ c ∈ C, c ∈ S ∧ r ≤ c := by
    rintro r ⟨hr₀, hr_feas⟩
    let U := decodedSet ξ₀ h r Γ
    by_cases hU : U.Nonempty
    · let D := Finset.univ.filter fun k ↦ r ≤ phaseOneRate ξ₀ (h k) Γ ∨ r ≤ r2 U k
      let r₁ : ℝ := U.inf' hU (fun j ↦ phaseOneRate ξ₀ (h j) Γ)
      have hr_le_r₁ : r ≤ r₁ := by
        rw [Finset.le_inf'_iff]
        exact fun j hj ↦ (mem_decodedSet_iff ξ₀ h r Γ j).mp hj
      have hr₁_C : r₁ ∈ C := by
        obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hU (fun j ↦ phaseOneRate ξ₀ (h j) Γ)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, hj₀_eq.symm⟩))
      let c : ℝ := if hDU : (D \ U).Nonempty then
        min r₁ ((D \ U).inf' hDU (fun k ↦ r2 U k)) else r₁
      have hr_le_c : r ≤ c := by
        dsimp only [c]; split_ifs with hDU
        · refine le_min hr_le_r₁ ?_
          rw [Finset.le_inf'_iff]
          intro k hk
          obtain ⟨hkD, hkU⟩ := Finset.mem_sdiff.mp hk
          rcases (Finset.mem_filter.mp hkD).2 with h1 | h2
          · exact (hkU ((mem_decodedSet_iff ξ₀ h r Γ k).mpr h1)).elim
          · exact h2
        · exact hr_le_r₁
      have hc_le_r₁ : c ≤ r₁ := by
        dsimp only [c]
        split_ifs with hDU
        · exact min_le_left _ _
        · exact le_rfl
      have hc_C : c ∈ C := by
        dsimp only [c]; split_ifs with hDU
        · rcases min_choice r₁ ((D \ U).inf' hDU (fun k ↦ r2 U k)) with heq | heq
          · rw [heq]; exact hr₁_C
          · rw [heq]
            obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hDU (fun k ↦ r2 U k)
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(U, k₀),
              Finset.mem_product.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ U), Finset.mem_univ k₀⟩,
              hk₀_eq.symm⟩)
        · exact hr₁_C
      have hdec_c : decodedSet ξ₀ h c Γ = U := by
        apply Finset.Subset.antisymm (decodedSet_anti_rate ξ₀ h hr_le_c Γ)
        intro j hj; rw [mem_decodedSet_iff]
        exact hc_le_r₁.trans (Finset.inf'_le (fun u ↦ phaseOneRate ξ₀ (h u) Γ) hj)
      have hc_S : c ∈ S := by
        refine ⟨hr₀.trans hr_le_c, hr_feas.trans ?_⟩
        rw [perfAvgSuccessProbWith_eq_card_decoded hK,
          perfAvgSuccessProbWith_eq_card_decoded hK, hdec_c]
        have hU_def : decodedSet ξ₀ h r Γ = U := rfl
        rw [hU_def]
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_))
          (by positivity)
        intro k hkD; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ k, ?_⟩
        by_cases hkU : k ∈ U
        · exact Or.inl (hc_le_r₁.trans (Finset.inf'_le (fun u ↦ phaseOneRate ξ₀ (h u) Γ) hkU))
        · have hkDU : k ∈ D \ U := Finset.mem_sdiff.mpr ⟨hkD, hkU⟩
          have hDU : (D \ U).Nonempty := ⟨k, hkDU⟩
          have hc_le_r₂ : c ≤ (D \ U).inf' hDU (fun u ↦ r2 U u) := by
            dsimp only [c]; rw [dite_eq_left hDU]; exact min_le_right _ _
          exact Or.inr (hc_le_r₂.trans (Finset.inf'_le (fun u ↦ r2 U u) hkDU))
      exact ⟨c, hc_C, hc_S, hr_le_c⟩
    · have hU_eq : decodedSet ξ₀ h r Γ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      have hr_zero : r = 0 := by
        by_contra hne
        have hr_pos : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm hne)
        have hprob0 : perfAvgSuccessProbWith ξ₀ h r2 r Γ = 0 := by
          rw [perfAvgSuccessProbWith_eq_card_decoded hK, hU_eq]
          have hfilt_empty : (Finset.univ.filter fun k ↦
              r ≤ phaseOneRate ξ₀ (h k) Γ ∨ r ≤ r2 ∅ k) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro k hk
            rcases (Finset.mem_filter.mp hk).2 with h1 | h2
            · have hkU : k ∈ decodedSet ξ₀ h r Γ := (mem_decodedSet_iff ξ₀ h r Γ k).mpr h1
              rw [hU_eq] at hkU; exact Finset.notMem_empty k hkU
            · rw [hr2_empty k] at h2; linarith
          simp [hfilt_empty]
        linarith
      exact ⟨0, h0_C, h0_mem, hr_zero.le⟩
  let CF := C.filter (fun c ↦ c ∈ S)
  have hCF_ne : CF.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_C, h0_mem⟩⟩
  let r_star := CF.max' hCF_ne
  have hr_star_S : r_star ∈ S := (Finset.mem_filter.mp (Finset.max'_mem CF hCF_ne)).2
  have hsup_eq : perfMaxRate ξ₀ h r2 ε Γ = r_star := by
    rw [perfMaxRate_def]
    refine le_antisymm (csSup_le ⟨0, h0_mem⟩ fun r hr ↦ ?_)
      (le_perfMaxRate hK hξ₀ h hr2_empty hε₁ hΓ hr_star_S.1 hr_star_S.2)
    obtain ⟨c, hcC, hcS, hrc⟩ := hdom r hr
    exact hrc.trans (Finset.le_max' CF c (Finset.mem_filter.mpr ⟨hcC, hcS⟩))
  rw [hsup_eq]; exact hr_star_S

/-- Specialization of `perfAvgSuccessProbWith_perfMaxRate_ge` to coherent `phaseTwoRate`. -/
theorem perfAvgSuccessProb_perfMaxRate_ge {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : Γ.toMatrix.PosSemidef) :
    0 ≤ perfMaxRate ξ₀ h (phaseTwoRate ξ hd2d) ε Γ ∧
      1 - ε ≤ perfAvgSuccessProb ξ₀ h ξ hd2d
        (perfMaxRate ξ₀ h (phaseTwoRate ξ hd2d) ε Γ) Γ :=
  perfAvgSuccessProbWith_perfMaxRate_ge hK hξ₀ h (phaseTwoRate_empty ξ hd2d) hε₀ hε₁ hΓ

/-- The average multicast rate `avgMulticastRate (perfAvgSuccessProbWith ξ₀ h r2) ε Γ` equals
`halfDuplexRate (perfMaxRate ξ₀ h r2 ε Γ)` whenever `0 < K`, `0 ≤ ξ₀`, `r2 ∅ = 0`,
`0 ≤ ε < 1`, and `Γ` is positive semidefinite. -/
theorem avgMulticastRate_eq_halfDuplexRate_perfMaxRate {M K : ℕ} (hK : 0 < K)
    {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀) (h : Fin K → EuclideanSpace ℂ (Fin M))
    {r2 : Finset (Fin K) → Fin K → ℝ} (hr2_empty : ∀ k, r2 ∅ k = 0)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : Γ.toMatrix.PosSemidef) :
    avgMulticastRate (perfAvgSuccessProbWith ξ₀ h r2) ε Γ =
      halfDuplexRate (perfMaxRate ξ₀ h r2 ε Γ) := by
  obtain ⟨hr_nn, hr_feas⟩ := perfAvgSuccessProbWith_perfMaxRate_ge hK hξ₀ h hr2_empty hε₀ hε₁ hΓ
  rw [avgMulticastRate_def]
  apply le_antisymm
  · refine csSup_le ⟨halfDuplexRate 0, 0, le_rfl, ?_, rfl⟩ ?_
    · rw [perfAvgSuccessProbWith_zero hK hξ₀ h r2 hΓ]; linarith
    · rintro _ ⟨r, hr₀, hfeas, rfl⟩
      rw [halfDuplexRate_def, halfDuplexRate_def]
      exact mul_le_mul_of_nonneg_left
        (le_perfMaxRate hK hξ₀ h hr2_empty hε₁ hΓ hr₀ hfeas) (by norm_num)
  · refine le_csSup ⟨halfDuplexRate (perfMaxRate ξ₀ h r2 ε Γ), ?_⟩
      ⟨perfMaxRate ξ₀ h r2 ε Γ, hr_nn, hr_feas, rfl⟩
    rintro _ ⟨r, hr₀, hfeas, rfl⟩
    rw [halfDuplexRate_def, halfDuplexRate_def]
    exact mul_le_mul_of_nonneg_left
      (le_perfMaxRate hK hξ₀ h hr2_empty hε₁ hΓ hr₀ hfeas) (by norm_num)

end RateMaximization

/-! ### 3. Iterative D2D-MAM Alternating Optimization and Finite-Step Convergence -/

section D2DMAMAlgorithm

/-- One alternating iteration mapping an active Phase-1 UE subset `U` to the updated triple
`(Γ', r', U')` of transmit covariance, maximum feasible multicast rate, and decoded Phase-1 UE
subset (with guarded `(0, 0, ∅)` fallback if `U = ∅`). -/
noncomputable def d2dMamStep {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (U : Finset (Fin K)) :
    Matrix.HermFrobenius (Fin M) × ℝ × Finset (Fin K) :=
  if hU : U.Nonempty then
    let Γ := mamCov h U hU
    let r := perfMaxRate ξ₀ h r2 ε Γ
    (Γ, r, decodedSet ξ₀ h r Γ)
  else
    (0, 0, ∅)

/-- Definitional unfolding of `d2dMamStep`. -/
theorem d2dMamStep_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (U : Finset (Fin K)) :
    d2dMamStep ξ₀ h r2 ε U =
      if hU : U.Nonempty then
        let Γ := mamCov h U hU
        let r := perfMaxRate ξ₀ h r2 ε Γ
        (Γ, r, decodedSet ξ₀ h r Γ)
      else
        (0, 0, ∅) := by rfl

/-- Sequence of Phase-1 UE subsets $\mathcal{U}^{(n)}$ generated by alternating rate-covariance
optimization, initialized at $\mathcal{U}^{(0)} = \mathcal{K}$. -/
noncomputable def d2dMamState {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) : ℕ → Finset (Fin K)
  | 0 => Finset.univ
  | n + 1 => (d2dMamStep ξ₀ h r2 ε (d2dMamState ξ₀ h r2 ε n)).2.2

/-- Initial state `d2dMamState ... 0 = Finset.univ`. -/
@[simp] theorem d2dMamState_zero {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) :
    d2dMamState ξ₀ h r2 ε 0 = Finset.univ := by rfl

/-- Recurrence for `d2dMamState`. -/
theorem d2dMamState_succ_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (n : ℕ) :
    d2dMamState ξ₀ h r2 ε (n + 1) =
      (d2dMamStep ξ₀ h r2 ε (d2dMamState ξ₀ h r2 ε n)).2.2 := by rfl

/-- Sequence of transmit covariances $\mathbf{\Gamma}^{(n)}$ (`0` at index `0`, and covariance
update at iteration `n + 1`). -/
noncomputable def d2dMamCov {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) : ℕ → Matrix.HermFrobenius (Fin M)
  | 0 => 0
  | n + 1 => (d2dMamStep ξ₀ h r2 ε (d2dMamState ξ₀ h r2 ε n)).1

/-- Initial covariance `d2dMamCov ... 0 = 0`. -/
@[simp] theorem d2dMamCov_zero {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) :
    d2dMamCov ξ₀ h r2 ε 0 = 0 := by rfl

/-- Recurrence for `d2dMamCov`. -/
theorem d2dMamCov_succ_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (n : ℕ) :
    d2dMamCov ξ₀ h r2 ε (n + 1) =
      (d2dMamStep ξ₀ h r2 ε (d2dMamState ξ₀ h r2 ε n)).1 := by rfl

/-- Sequence of multicast rates $r^{(n)}$ (`0` at index `0`, and rate-maximization update at
iteration `n + 1`). -/
noncomputable def d2dMamRate {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (d2dMamStep ξ₀ h r2 ε (d2dMamState ξ₀ h r2 ε n)).2.1

/-- Initial rate `d2dMamRate ... 0 = 0`. -/
@[simp] theorem d2dMamRate_zero {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) :
    d2dMamRate ξ₀ h r2 ε 0 = 0 := by rfl

/-- Recurrence for `d2dMamRate`. -/
theorem d2dMamRate_succ_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (n : ℕ) :
    d2dMamRate ξ₀ h r2 ε (n + 1) =
      (d2dMamStep ξ₀ h r2 ε (d2dMamState ξ₀ h r2 ε n)).2.1 := by rfl

/-- Every iterate `d2dMamCov ξ₀ h r2 ε n` is a valid feasible transmit covariance matrix. -/
theorem isTransmitCov_d2dMamCov {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ) (n : ℕ) :
    IsTransmitCov (d2dMamCov ξ₀ h r2 ε n) := by
  cases n with
  | zero => exact isTransmitCov_zero
  | succ m =>
      rw [d2dMamCov_succ_def, d2dMamStep_def]
      split_ifs with hU
      · exact isTransmitCov_mamCov h _ hU
      · exact isTransmitCov_zero

/-- Every active Phase-1 subset `d2dMamState ξ₀ h r2 ε n` is nonempty whenever `0 < K`,
`0 ≤ ξ₀`, `r2 ∅ = 0`, and `0 ≤ ε < 1`. -/
theorem d2dMamState_nonempty {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    (d2dMamState ξ₀ h r2 ε n).Nonempty := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  induction n with
  | zero => simpa using huniv
  | succ m ih =>
      rw [d2dMamState_succ_def, d2dMamStep_def, dite_eq_left ih]
      let Γ := mamCov h (d2dMamState ξ₀ h r2 ε m) ih
      have hΓ_psd : Γ.toMatrix.PosSemidef :=
        ((isTransmitCov_iff _).mp (isTransmitCov_mamCov h _ ih)).1
      have hr_le := perfMaxRate_le_sup_phaseOneRate hK hξ₀ h hr2_empty hε₀ hε₁ hΓ_psd
      obtain ⟨k₀, _, hk₀_eq⟩ :=
        Finset.exists_mem_eq_sup' huniv (fun k ↦ phaseOneRate ξ₀ (h k) Γ)
      exact ⟨k₀, (mem_decodedSet_iff ξ₀ h _ Γ k₀).mpr (hr_le.trans_eq hk₀_eq)⟩

/-- Covariance update formula `d2dMamCov ... (n + 1) = mamCov h (d2dMamState ... n) _`. -/
theorem d2dMamCov_succ {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    d2dMamCov ξ₀ h r2 ε (n + 1) =
      mamCov h (d2dMamState ξ₀ h r2 ε n)
        (d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n) := by
  rw [d2dMamCov_succ_def, d2dMamStep_def,
    dite_eq_left (d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n)]

/-- Rate-maximization update formula `d2dMamRate ... (n + 1) = perfMaxRate ... Γ^{(n+1)}`. -/
theorem d2dMamRate_succ {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    d2dMamRate ξ₀ h r2 ε (n + 1) =
      perfMaxRate ξ₀ h r2 ε (d2dMamCov ξ₀ h r2 ε (n + 1)) := by
  rw [d2dMamRate_succ_def, d2dMamCov_succ_def, d2dMamStep_def,
    dite_eq_left (d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n)]

/-- Decoded-subset update formula for `d2dMamState ... (n + 1)`. -/
theorem d2dMamState_succ {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    d2dMamState ξ₀ h r2 ε (n + 1) =
      decodedSet ξ₀ h (d2dMamRate ξ₀ h r2 ε (n + 1)) (d2dMamCov ξ₀ h r2 ε (n + 1)) := by
  rw [d2dMamState_succ_def, d2dMamRate_succ_def, d2dMamCov_succ_def, d2dMamStep_def,
    dite_eq_left (d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n)]

/-- The first iterate `d2dMamRate ξ₀ h r2 ε 1` is always at least the single-phase
`multicastCapacity ξ₀ h hK`. -/
theorem multicastCapacity_le_d2dMamRate_one {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    multicastCapacity ξ₀ h hK ≤ d2dMamRate ξ₀ h r2 ε 1 := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  rw [d2dMamRate_succ hK hξ₀ h hr2_empty hε₀ hε₁ 0,
    d2dMamCov_succ hK hξ₀ h hr2_empty hε₀ hε₁ 0]
  let Γ₁ := mamCov h (d2dMamState ξ₀ h r2 ε 0)
    (d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ 0)
  have hΓ₁_cov : IsTransmitCov Γ₁ := isTransmitCov_mamCov h _ _
  have hΓ₁_psd : Γ₁.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓ₁_cov).1
  have hne_cov : (transmitCovSet M).Nonempty :=
    ⟨0, (mem_transmitCovSet_iff 0).mpr isTransmitCov_zero⟩
  have hcap_eq : multicastCapacity ξ₀ h hK = singlePhaseRate ξ₀ h hK Γ₁ := by
    rw [multicastCapacity_eq_logb hξ₀ h hK, singlePhaseRate_eq_logb hξ₀ h hK hΓ₁_psd]
    have hmax : IsMaxOn (subsetMinQuadForm h Finset.univ huniv) (transmitCovSet M) Γ₁ := by
      intro Γ' hΓ'
      change subsetMinQuadForm h Finset.univ huniv Γ' ≤
        subsetMinQuadForm h Finset.univ huniv Γ₁
      have heq_fn (Γ : Matrix.HermFrobenius (Fin M)) :
          subsetMinQuadForm h Finset.univ huniv Γ =
            subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε 0)
              (d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ 0) Γ := by
        simp only [subsetMinQuadForm_def, d2dMamState_zero]
      rw [heq_fn Γ', heq_fn Γ₁]
      exact mamCov_isMaxOn h _ _ hΓ'
    have hsup_eq : sSup ((subsetMinQuadForm h Finset.univ huniv) '' transmitCovSet M) =
        subsetMinQuadForm h Finset.univ huniv Γ₁ :=
      le_antisymm
        (csSup_le (Set.Nonempty.image _ hne_cov) (by rintro _ ⟨Γ', hΓ', rfl⟩; exact hmax hΓ'))
        (le_csSup (isCompact_transmitCovSet M |>.image
          (continuous_subsetMinQuadForm h Finset.univ huniv)).bddAbove
          ⟨Γ₁, (mem_transmitCovSet_iff Γ₁).mpr hΓ₁_cov, rfl⟩)
    rw [hsup_eq]
  rw [hcap_eq]
  refine le_perfMaxRate hK hξ₀ h hr2_empty hε₁ hΓ₁_psd ?_ ?_
  · rw [singlePhaseRate_def, Finset.le_inf'_iff]
    exact fun k _ ↦ phaseOneRate_nonneg hξ₀ (h k) hΓ₁_psd
  · rw [perfAvgSuccessProbWith_eq_card_decoded hK]
    have hfilt : (Finset.univ.filter fun k ↦
        singlePhaseRate ξ₀ h hK Γ₁ ≤ phaseOneRate ξ₀ (h k) Γ₁ ∨
          singlePhaseRate ξ₀ h hK Γ₁ ≤ r2 (decodedSet ξ₀ h (singlePhaseRate ξ₀ h hK Γ₁) Γ₁) k) =
        Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine Or.inl ?_
      rw [singlePhaseRate_def]
      exact Finset.inf'_le (fun j ↦ phaseOneRate ξ₀ (h j) Γ₁) (Finset.mem_univ k)
    rw [hfilt, Finset.card_fin, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')]
    linarith

/-- Minimum quadratic gain over `d2dMamState ... n` increases from `d2dMamCov ... n` to
`d2dMamCov ... (n + 1)`. -/
theorem subsetMinQuadForm_d2dMamCov_ge {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ)
    (n : ℕ) (hUn : (d2dMamState ξ₀ h r2 ε n).Nonempty) :
    subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε n) ≤
      subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε (n + 1)) := by
  rw [d2dMamCov_succ_def, d2dMamStep_def, dite_eq_left hUn]
  exact mamCov_isMaxOn h (d2dMamState ξ₀ h r2 ε n) hUn
    ((mem_transmitCovSet_iff _).mpr (isTransmitCov_d2dMamCov ξ₀ h r2 ε n))

/-- Logarithmic minimum-gain inequality between consecutive transmit covariances on
`d2dMamState ... n`. -/
theorem logb_subsetMinQuadForm_d2dMamCov_ge {M K : ℕ} {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ)
    (n : ℕ) (hUn : (d2dMamState ξ₀ h r2 ε n).Nonempty) :
    Real.logb 2 (1 + ξ₀ *
        subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε n)) ≤
      Real.logb 2 (1 + ξ₀ *
        subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε (n + 1))) := by
  have hpsd_n : (d2dMamCov ξ₀ h r2 ε n).toMatrix.PosSemidef :=
    ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov ξ₀ h r2 ε n)).1
  have hle := subsetMinQuadForm_d2dMamCov_ge ξ₀ h r2 ε n hUn
  have hx1 : 0 < 1 + ξ₀ *
      subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε n) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (mul_nonneg hξ₀ (subsetMinQuadForm_nonneg h _ hUn hpsd_n)))
  have hx2 : 0 < 1 + ξ₀ *
      subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε (n + 1)) :=
    lt_of_lt_of_le hx1 (add_le_add_right (mul_le_mul_of_nonneg_left hle hξ₀) 1)
  exact (Real.logb_le_logb (by norm_num) hx1 hx2).mpr
    (add_le_add_right (mul_le_mul_of_nonneg_left hle hξ₀) 1)

/-- At every iteration `n`, `d2dMamRate ... n` is bounded above by the minimum first-phase
rate on `d2dMamState ... n` under `d2dMamCov ... n`. -/
theorem d2dMamRate_le_logb_subsetMinQuadForm {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    let hUn := d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n
    d2dMamRate ξ₀ h r2 ε n ≤
      Real.logb 2 (1 + ξ₀ *
        subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε n)) := by
  intro hUn
  cases n with
  | zero =>
      rw [d2dMamRate_zero, d2dMamCov_zero]
      exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right
        (mul_nonneg hξ₀ (subsetMinQuadForm_nonneg h _ hUn Matrix.PosSemidef.zero)))
  | succ m =>
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hUn
        (fun k ↦ quadForm (d2dMamCov ξ₀ h r2 ε (m + 1)) (h k))
      have hk₀_dec : k₀ ∈ decodedSet ξ₀ h (d2dMamRate ξ₀ h r2 ε (m + 1))
          (d2dMamCov ξ₀ h r2 ε (m + 1)) := by
        rw [← d2dMamState_succ hK hξ₀ h hr2_empty hε₀ hε₁ m]; exact hk₀_mem
      rw [mem_decodedSet_iff, phaseOneRate_def] at hk₀_dec
      rw [subsetMinQuadForm_def, hk₀_eq]; exact hk₀_dec

/-- Every UE in `d2dMamState ... n` continues to achieve first-phase rate at least
`d2dMamRate ... n` under the updated covariance `d2dMamCov ... (n + 1)`. -/
theorem d2dMamState_subset_decodedSet_succ {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    d2dMamState ξ₀ h r2 ε n ⊆
      decodedSet ξ₀ h (d2dMamRate ξ₀ h r2 ε n) (d2dMamCov ξ₀ h r2 ε (n + 1)) := by
  let hUn := d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n
  have hpsd_succ : (d2dMamCov ξ₀ h r2 ε (n + 1)).toMatrix.PosSemidef :=
    ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov ξ₀ h r2 ε (n + 1))).1
  have hr_le := (d2dMamRate_le_logb_subsetMinQuadForm hK hξ₀ h hr2_empty hε₀ hε₁ n).trans
    (logb_subsetMinQuadForm_d2dMamCov_ge hξ₀ h r2 ε n hUn)
  intro k hk
  rw [mem_decodedSet_iff, phaseOneRate_def]
  have hmin_le := subsetMinQuadForm_le h hUn (d2dMamCov ξ₀ h r2 ε (n + 1)) hk
  have hx1 : 0 < 1 + ξ₀ *
      subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn (d2dMamCov ξ₀ h r2 ε (n + 1)) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (mul_nonneg hξ₀ (subsetMinQuadForm_nonneg h _ hUn hpsd_succ)))
  have hx2 : 0 < 1 + ξ₀ * quadForm (d2dMamCov ξ₀ h r2 ε (n + 1)) (h k) :=
    lt_of_lt_of_le hx1 (add_le_add_right (mul_le_mul_of_nonneg_left hmin_le hξ₀) 1)
  exact hr_le.trans ((Real.logb_le_logb (by norm_num) hx1 hx2).mpr
    (add_le_add_right (mul_le_mul_of_nonneg_left hmin_le hξ₀) 1))

/-- Set-inclusion monotonicity predicate for a second-phase rate functional `r2`: enlarging
the decoded Phase-1 relay set never decreases any UE's second-phase rate. -/
def MonotonePhaseTwo {K : ℕ} (r2 : Finset (Fin K) → Fin K → ℝ) : Prop :=
  ∀ ⦃U₁ U₂ : Finset (Fin K)⦄, U₁ ⊆ U₂ → ∀ k, r2 U₁ k ≤ r2 U₂ k

/-- Definitional unfolding of `MonotonePhaseTwo`. -/
theorem monotonePhaseTwo_def {K : ℕ} (r2 : Finset (Fin K) → Fin K → ℝ) :
    MonotonePhaseTwo r2 =
      (∀ ⦃U₁ U₂ : Finset (Fin K)⦄, U₁ ⊆ U₂ → ∀ k, r2 U₁ k ≤ r2 U₂ k) := by rfl

/-- Equivalence characterizing `MonotonePhaseTwo`. -/
@[simp, grind =] theorem monotonePhaseTwo_iff {K : ℕ} (r2 : Finset (Fin K) → Fin K → ℝ) :
    MonotonePhaseTwo r2 ↔
      ∀ ⦃U₁ U₂ : Finset (Fin K)⦄, U₁ ⊆ U₂ → ∀ k, r2 U₁ k ≤ r2 U₂ k := by rfl

/-- Non-coherent second-phase power combining `phaseTwoPowerRate ξ hd2d` satisfies
`MonotonePhaseTwo` whenever `0 ≤ ξ j` for all `j`. -/
theorem monotonePhaseTwo_phaseTwoPowerRate {K : ℕ} {ξ : Fin K → ℝ} (hξ : ∀ j, 0 ≤ ξ j)
    (hd2d : Fin K → Fin K → ℂ) :
    MonotonePhaseTwo (phaseTwoPowerRate ξ hd2d) :=
  fun _ _ hU k ↦ phaseTwoPowerRate_mono hξ hd2d hU k

/-- Coherent second-phase combining `phaseTwoRate ξ hd2d` satisfies `MonotonePhaseTwo`
whenever all D2D channel coefficients are real and nonnegative. -/
theorem monotonePhaseTwo_phaseTwoRate_of_nonneg_re {K : ℕ} (ξ : Fin K → ℝ)
    {hd2d : Fin K → Fin K → ℂ}
    (hd2d_real : ∀ j k, (hd2d j k).im = 0 ∧ 0 ≤ (hd2d j k).re) :
    MonotonePhaseTwo (phaseTwoRate ξ hd2d) := by
  intro U₁ U₂ hU k
  rw [phaseTwoRate_def, phaseTwoRate_def]
  have hterm_eq (j : Fin K) :
      (Real.sqrt (ξ j) : ℂ) * hd2d j k = ((Real.sqrt (ξ j) * (hd2d j k).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    congr 1
    exact Complex.ext rfl (by simp [(hd2d_real j k).1])
  have hnorm_eq (U : Finset (Fin K)) :
      ‖∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k‖ =
        ∑ j ∈ U.erase k, Real.sqrt (ξ j) * (hd2d j k).re := by
    simp_rw [hterm_eq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd2d_real j k).2
  rw [hnorm_eq U₁, hnorm_eq U₂]
  have hS₁_nn : 0 ≤ ∑ j ∈ U₁.erase k, Real.sqrt (ξ j) * (hd2d j k).re :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd2d_real j k).2
  have hS_le : ∑ j ∈ U₁.erase k, Real.sqrt (ξ j) * (hd2d j k).re ≤
      ∑ j ∈ U₂.erase k, Real.sqrt (ξ j) * (hd2d j k).re :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase k hU)
      fun j _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hd2d_real j k).2
  have hsq : (∑ j ∈ U₁.erase k, Real.sqrt (ξ j) * (hd2d j k).re) ^ 2 ≤
      (∑ j ∈ U₂.erase k, Real.sqrt (ξ j) * (hd2d j k).re) ^ 2 := by nlinarith
  exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
    (add_le_add_right hsq 1)

/-- One-step rate monotonicity: under `MonotonePhaseTwo r2`, the multicast rate sequence
`d2dMamRate` never decreases from iteration `n` to `n + 1`. -/
theorem d2dMamRate_le_succ {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) (hr2_mono : MonotonePhaseTwo r2)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    d2dMamRate ξ₀ h r2 ε n ≤ d2dMamRate ξ₀ h r2 ε (n + 1) := by
  have hpsd_succ : (d2dMamCov ξ₀ h r2 ε (n + 1)).toMatrix.PosSemidef :=
    ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov ξ₀ h r2 ε (n + 1))).1
  cases n with
  | zero =>
      rw [d2dMamRate_zero, d2dMamRate_succ hK hξ₀ h hr2_empty hε₀ hε₁ 0]
      exact (perfAvgSuccessProbWith_perfMaxRate_ge hK hξ₀ h hr2_empty hε₀ hε₁ hpsd_succ).1
  | succ m =>
      have hpsd_n : (d2dMamCov ξ₀ h r2 ε (m + 1)).toMatrix.PosSemidef :=
        ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov ξ₀ h r2 ε (m + 1))).1
      obtain ⟨hr_nn, hr_feas⟩ :=
        perfAvgSuccessProbWith_perfMaxRate_ge hK hξ₀ h hr2_empty hε₀ hε₁ hpsd_n
      rw [← d2dMamRate_succ hK hξ₀ h hr2_empty hε₀ hε₁ m] at hr_nn hr_feas
      have hsub_dec : decodedSet ξ₀ h (d2dMamRate ξ₀ h r2 ε (m + 1))
          (d2dMamCov ξ₀ h r2 ε (m + 1)) ⊆
          decodedSet ξ₀ h (d2dMamRate ξ₀ h r2 ε (m + 1)) (d2dMamCov ξ₀ h r2 ε (m + 2)) := by
        rw [← d2dMamState_succ hK hξ₀ h hr2_empty hε₀ hε₁ m]
        exact d2dMamState_subset_decodedSet_succ hK hξ₀ h hr2_empty hε₀ hε₁ (m + 1)
      have hfeas_succ : 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2
          (d2dMamRate ξ₀ h r2 ε (m + 1)) (d2dMamCov ξ₀ h r2 ε (m + 2)) := by
        refine hr_feas.trans ?_
        rw [perfAvgSuccessProbWith_eq_card_decoded hK,
          perfAvgSuccessProbWith_eq_card_decoded hK]
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_))
          (by positivity)
        intro k hk; rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ k, ?_⟩
        rcases hk.2 with h1 | h2
        · exact Or.inl ((mem_decodedSet_iff ξ₀ h _ _ k).mp
            (hsub_dec ((mem_decodedSet_iff ξ₀ h _ _ k).mpr h1)))
        · exact Or.inr (h2.trans (hr2_mono hsub_dec k))
      rw [d2dMamRate_succ hK hξ₀ h hr2_empty hε₀ hε₁ (m + 1)]
      exact le_perfMaxRate hK hξ₀ h hr2_empty hε₁ hpsd_succ hr_nn hfeas_succ

/-- Monotonicity of `n ↦ d2dMamRate ξ₀ h r2 ε n` across all iterations under
`MonotonePhaseTwo`. -/
theorem d2dMamRate_mono {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) (hr2_mono : MonotonePhaseTwo r2)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    Monotone (d2dMamRate ξ₀ h r2 ε) :=
  monotone_nat_of_le_succ (d2dMamRate_le_succ hK hξ₀ h hr2_empty hr2_mono hε₀ hε₁)

/-- Bisection interval bound for `d2dMamRate ... (n + 1)`: the updated multicast rate lies
between the previous rate `d2dMamRate ... n` and the maximum first-phase rate across UEs. -/
theorem d2dMamRate_mem_bisection_Icc {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) (hr2_mono : MonotonePhaseTwo r2)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    d2dMamRate ξ₀ h r2 ε (n + 1) ∈
      Icc (d2dMamRate ξ₀ h r2 ε n)
        ((Finset.univ : Finset (Fin K)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
          (fun k ↦ phaseOneRate ξ₀ (h k) (d2dMamCov ξ₀ h r2 ε (n + 1)))) := by
  refine ⟨d2dMamRate_le_succ hK hξ₀ h hr2_empty hr2_mono hε₀ hε₁ n, ?_⟩
  rw [d2dMamRate_succ hK hξ₀ h hr2_empty hε₀ hε₁ n]
  exact perfMaxRate_le_sup_phaseOneRate hK hξ₀ h hr2_empty hε₀ hε₁
    ((isTransmitCov_iff _).mp (isTransmitCov_d2dMamCov ξ₀ h r2 ε (n + 1))).1

/-- Finite-step termination: under `MonotonePhaseTwo r2`, the stopping condition
`d2dMamRate ... (n + 1) = d2dMamRate ... n` holds at some `1 ≤ n ≤ 2 ^ K + 1`. -/
theorem exists_d2dMam_converges {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) (hr2_mono : MonotonePhaseTwo r2)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 ^ K + 1 ∧
      d2dMamRate ξ₀ h r2 ε (n + 1) = d2dMamRate ξ₀ h r2 ε n := by
  have hcard : Fintype.card (Finset (Fin K)) < Fintype.card (Fin (2 ^ K + 1)) := by
    rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (2 ^ K + 1) ↦ d2dMamState ξ₀ h r2 ε t.val) hcard
  have hmono := d2dMamRate_mono hK hξ₀ h hr2_empty hr2_mono hε₀ hε₁
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij_ne.symm)
  have hval_lt : i.val < j.val := hij_lt
  have hrate_eq : d2dMamRate ξ₀ h r2 ε (i.val + 1) = d2dMamRate ξ₀ h r2 ε (j.val + 1) := by
    rw [d2dMamRate_succ_def, d2dMamRate_succ_def, hij_eq]
  refine ⟨i.val + 1, by omega, by omega, le_antisymm ?_ (hmono (Nat.le_succ _))⟩
  exact (hmono (by omega : i.val + 2 ≤ j.val + 1)).trans_eq hrate_eq.symm

/-- Whenever two consecutive Phase-1 subsets coincide
(`d2dMamState ... (n + 1) = d2dMamState ... n`), the subsequent covariances and multicast
rates remain stationary. -/
theorem d2dMamRate_eq_of_d2dMamState_eq {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ)
    {n : ℕ} (heq : d2dMamState ξ₀ h r2 ε (n + 1) = d2dMamState ξ₀ h r2 ε n) :
    d2dMamCov ξ₀ h r2 ε (n + 2) = d2dMamCov ξ₀ h r2 ε (n + 1) ∧
      d2dMamRate ξ₀ h r2 ε (n + 2) = d2dMamRate ξ₀ h r2 ε (n + 1) := by
  exact ⟨by rw [d2dMamCov_succ_def, d2dMamCov_succ_def, heq],
    by rw [d2dMamRate_succ_def, d2dMamRate_succ_def, heq]⟩

/-- Coordinate-wise optimality of every iterate `(r^{(n+1)}, Γ^{(n+1)})`: `Γ^{(n+1)}` is
feasible and globally maximizes `subsetMinQuadForm` over `transmitCovSet M` for
`d2dMamState ... n`, while `r^{(n+1)}` is nonnegative, meets the reliability constraint, and
globally maximizes `halfDuplexRate` over all feasible rates at `Γ^{(n+1)}`. -/
theorem d2dMam_isAlternatingOpt {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    let hUn := d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n
    let Γ_star := d2dMamCov ξ₀ h r2 ε (n + 1)
    let r_star := d2dMamRate ξ₀ h r2 ε (n + 1)
    IsTransmitCov Γ_star ∧
      IsMaxOn (subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn) (transmitCovSet M) Γ_star ∧
      0 ≤ r_star ∧
      1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r_star Γ_star ∧
      (0 < r_star → ProblemFeasible (perfAvgSuccessProbWith ξ₀ h r2) ε r_star Γ_star) ∧
      ∀ r ≥ 0, 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ_star →
        halfDuplexRate r ≤ halfDuplexRate r_star := by
  intro hUn Γ_star r_star
  have hcov : IsTransmitCov Γ_star := isTransmitCov_d2dMamCov ξ₀ h r2 ε (n + 1)
  have hpsd : Γ_star.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hcov).1
  have hcov_eq : Γ_star = mamCov h (d2dMamState ξ₀ h r2 ε n) hUn :=
    d2dMamCov_succ hK hξ₀ h hr2_empty hε₀ hε₁ n
  have hrate_eq : r_star = perfMaxRate ξ₀ h r2 ε Γ_star :=
    d2dMamRate_succ hK hξ₀ h hr2_empty hε₀ hε₁ n
  obtain ⟨hr_nn, hr_feas⟩ := perfAvgSuccessProbWith_perfMaxRate_ge hK hξ₀ h hr2_empty hε₀ hε₁ hpsd
  rw [← hrate_eq] at hr_nn hr_feas
  refine ⟨hcov, hcov_eq ▸ mamCov_isMaxOn h (d2dMamState ξ₀ h r2 ε n) hUn,
    hr_nn, hr_feas, fun hr_pos ↦ (problemFeasible_def _ _ _ _).mpr ⟨hr_pos, hcov, hr_feas⟩,
    fun r hr₀ hfeas ↦ ?_⟩
  rw [halfDuplexRate_def, halfDuplexRate_def, hrate_eq]
  exact mul_le_mul_of_nonneg_left
    (le_perfMaxRate hK hξ₀ h hr2_empty hε₁ hpsd hr₀ hfeas) (by norm_num)

/-- Fixed-subset bicoordinate optimality: when `d2dMamState ... (n + 1) = d2dMamState ... n`,
the output `(r*, Γ*)` simultaneously maximizes `subsetMinQuadForm` over `transmitCovSet M` on
its own decoded set `decodedSet ξ₀ h r* Γ*` and maximizes `halfDuplexRate` over feasible
rates at `Γ*`. -/
theorem d2dMamState_fixed_isAlternatingOpt {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) {n : ℕ}
    (hfix : d2dMamState ξ₀ h r2 ε (n + 1) = d2dMamState ξ₀ h r2 ε n) :
    let Γ_star := d2dMamCov ξ₀ h r2 ε (n + 1)
    let r_star := d2dMamRate ξ₀ h r2 ε (n + 1)
    let U_star := decodedSet ξ₀ h r_star Γ_star
    ∃ hU_star : U_star.Nonempty,
      IsTransmitCov Γ_star ∧
      IsMaxOn (subsetMinQuadForm h U_star hU_star) (transmitCovSet M) Γ_star ∧
      1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r_star Γ_star ∧
      ∀ r ≥ 0, 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r Γ_star →
        halfDuplexRate r ≤ halfDuplexRate r_star := by
  intro Γ_star r_star U_star
  have hU_eq : U_star = d2dMamState ξ₀ h r2 ε n := by
    dsimp [U_star, r_star, Γ_star]
    rw [← d2dMamState_succ hK hξ₀ h hr2_empty hε₀ hε₁ n, hfix]
  have hUn := d2dMamState_nonempty hK hξ₀ h hr2_empty hε₀ hε₁ n
  have hU_star : U_star.Nonempty := hU_eq ▸ hUn
  obtain ⟨hcov, hmax, _, hr_feas, _, hrate_opt⟩ :=
    d2dMam_isAlternatingOpt hK hξ₀ h hr2_empty hε₀ hε₁ n
  refine ⟨hU_star, hcov, fun Γ' hΓ' ↦ ?_, hr_feas, hrate_opt⟩
  change subsetMinQuadForm h U_star hU_star Γ' ≤ subsetMinQuadForm h U_star hU_star Γ_star
  have heq_fn (Γ : Matrix.HermFrobenius (Fin M)) :
      subsetMinQuadForm h U_star hU_star Γ =
        subsetMinQuadForm h (d2dMamState ξ₀ h r2 ε n) hUn Γ := by
    simp only [subsetMinQuadForm_def]; congr 1
  rw [heq_fn Γ', heq_fn Γ_star]
  exact hmax hΓ'

/-- Neighborhood optimality of `perfMaxRate` under strict Phase-1 threshold separation: if
`0 ≤ ξ₀`, `Γ*` is positive semidefinite, `r* = perfMaxRate ξ₀ h r2 ε Γ* > 0`, and no UE sits
on the Phase-1 decoding boundary (`∀ k, phaseOneRate ξ₀ (h k) Γ* ≠ r*`), then `decodedSet` is
locally constant around `(r*, Γ*)` and `r*` maximizes `halfDuplexRate` over all feasible pairs
in a Euclidean/Frobenius `δ`-neighborhood. -/
theorem perfMaxRate_local_max_of_phaseOne_ne {M K : ℕ} {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r2 : Finset (Fin K) → Fin K → ℝ) (ε : ℝ)
    {Γ_star : Matrix.HermFrobenius (Fin M)} (hΓ_psd : Γ_star.toMatrix.PosSemidef)
    {r_star : ℝ} (hr_eq : r_star = perfMaxRate ξ₀ h r2 ε Γ_star) (hr_pos : 0 < r_star)
    (hsep : ∀ k : Fin K, phaseOneRate ξ₀ (h k) Γ_star ≠ r_star) :
    ∃ δ > 0, ∀ (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)),
      |r - r_star| < δ → ‖Γ - Γ_star‖ < δ →
      ProblemFeasible (perfAvgSuccessProbWith ξ₀ h r2) ε r Γ →
      halfDuplexRate r ≤ halfDuplexRate r_star := by
  have hbdd : BddAbove {r' : ℝ | 0 ≤ r' ∧ 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r' Γ_star} := by
    by_contra hnb
    rw [hr_eq, perfMaxRate_def, Real.sSup_of_not_bddAbove hnb] at hr_pos
    exact lt_irrefl 0 hr_pos
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨1, zero_lt_one, fun r Γ _ _ hfeas ↦ ?_⟩
    rcases (problemFeasible_def _ _ _ _).mp hfeas with ⟨hr0, _, hr_ge⟩
    have hprob_eq : perfAvgSuccessProbWith ξ₀ h r2 r Γ =
        perfAvgSuccessProbWith ξ₀ h r2 r Γ_star := by
      simp [perfAvgSuccessProbWith_def, avgSuccessProb_def]
    rw [hprob_eq] at hr_ge
    rw [halfDuplexRate_def, halfDuplexRate_def, hr_eq, perfMaxRate_def]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨hr0.le, hr_ge⟩) (by norm_num)
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    have huniv : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
    let η : Fin K → ℝ := fun k ↦ |phaseOneRate ξ₀ (h k) Γ_star - r_star|
    have hη_pos : ∀ k : Fin K, 0 < η k := fun k ↦ abs_pos.mpr (sub_ne_zero.mpr (hsep k))
    have hcont : ∀ k : Fin K,
        ∃ δk > 0, ∀ Γ : Matrix.HermFrobenius (Fin M), ‖Γ - Γ_star‖ < δk →
          |phaseOneRate ξ₀ (h k) Γ - phaseOneRate ξ₀ (h k) Γ_star| < η k / 2 := by
      intro k
      have hpos1 : 0 < 1 + ξ₀ * quadForm Γ_star (h k) :=
        lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (mul_nonneg hξ₀ (quadForm_nonneg hΓ_psd (h k))))
      have hinner_cont : Continuous (fun Γ : Matrix.HermFrobenius (Fin M) ↦
          1 + ξ₀ * quadForm Γ (h k)) :=
        continuous_const.add (continuous_const.mul (continuous_quadForm (h k)))
      have hca : ContinuousAt (fun Γ ↦ phaseOneRate ξ₀ (h k) Γ) Γ_star := by
        have hcomp : (fun Γ ↦ phaseOneRate ξ₀ (h k) Γ) =
            (Real.logb 2) ∘ (fun Γ ↦ 1 + ξ₀ * quadForm Γ (h k)) := by
          ext Γ; exact phaseOneRate_def ξ₀ (h k) Γ
        rw [hcomp]
        exact ContinuousAt.comp (g := Real.logb 2)
          (f := fun Γ ↦ 1 + ξ₀ * quadForm Γ (h k))
          (Real.continuousAt_logb hpos1.ne') hinner_cont.continuousAt
      obtain ⟨δk, hδk_pos, hδk⟩ := Metric.continuousAt_iff.mp hca (η k / 2) (half_pos (hη_pos k))
      refine ⟨δk, hδk_pos, fun Γ hΓ ↦ ?_⟩
      have hd : dist Γ Γ_star < δk := by rwa [dist_eq_norm]
      have hres := hδk hd
      rwa [Real.dist_eq] at hres
    choose δf hδf_pos hδf_bound using hcont
    let δ : ℝ := Finset.univ.inf' huniv (fun k ↦ min (δf k) (η k / 2))
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff _).mpr fun k _ ↦ lt_min (hδf_pos k) (half_pos (hη_pos k))
    refine ⟨δ, hδ_pos, fun r Γ hr_ball hΓ_ball hfeas ↦ ?_⟩
    have hiff (k : Fin K) :
        r ≤ phaseOneRate ξ₀ (h k) Γ ↔ r ≤ phaseOneRate ξ₀ (h k) Γ_star := by
      have hmin := Finset.inf'_le (fun j ↦ min (δf j) (η j / 2)) (Finset.mem_univ k)
      have hr_lt : |r - r_star| < η k / 2 := hr_ball.trans_le (hmin.trans (min_le_right _ _))
      have hΓ_lt := hδf_bound k Γ (hΓ_ball.trans_le (hmin.trans (min_le_left _ _)))
      rcases lt_or_gt_of_ne (hsep k) with hlt | hgt
      · have hη_eq : η k = r_star - phaseOneRate ξ₀ (h k) Γ_star := by
          dsimp [η]; rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        rw [hη_eq] at hr_lt hΓ_lt
        exact iff_of_false (by linarith [(abs_lt.mp hr_lt).1, (abs_lt.mp hΓ_lt).2])
          (by linarith [(abs_lt.mp hr_lt).1])
      · have hη_eq : η k = phaseOneRate ξ₀ (h k) Γ_star - r_star := by
          dsimp [η]; exact abs_of_pos (sub_pos.mpr hgt)
        rw [hη_eq] at hr_lt hΓ_lt
        exact iff_of_true (by linarith [(abs_lt.mp hr_lt).2, (abs_lt.mp hΓ_lt).1])
          (by linarith [(abs_lt.mp hr_lt).2])
    have hdec_eq : decodedSet ξ₀ h r Γ = decodedSet ξ₀ h r Γ_star := by
      ext k; simp [mem_decodedSet_iff, hiff k]
    have hz1_eq : perfZ1 ξ₀ h r Γ = perfZ1 ξ₀ h r Γ_star := by
      ext k; simp [perfZ1_def, hiff k]
    have hprob_eq : perfAvgSuccessProbWith ξ₀ h r2 r Γ =
        perfAvgSuccessProbWith ξ₀ h r2 r Γ_star := by
      simp [perfAvgSuccessProbWith_def, hz1_eq, hdec_eq]
    rcases (problemFeasible_def _ _ _ _).mp hfeas with ⟨hr0, _, hr_ge⟩
    rw [hprob_eq] at hr_ge
    rw [halfDuplexRate_def, halfDuplexRate_def, hr_eq, perfMaxRate_def]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨hr0.le, hr_ge⟩) (by norm_num)

/-- Genuine Euclidean/Frobenius local optimality of any positive-rate output `(r*, Γ*)` with
`Γ* ∈ transmitCovSet M`, `r* = perfMaxRate ξ₀ h r2 ε Γ* > 0`, and strict Phase-1 threshold
separation (`∀ k, phaseOneRate ξ₀ (h k) Γ* ≠ r*`): `(r*, Γ*)` is feasible and locally
maximizes `halfDuplexRate` over all feasible `(r, Γ)` in a `δ`-ball. -/
theorem d2dMam_isLocalMax_of_phaseOne_ne {M K : ℕ} (hK : 0 < K) {ξ₀ : ℝ} (hξ₀ : 0 ≤ ξ₀)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) {r2 : Finset (Fin K) → Fin K → ℝ}
    (hr2_empty : ∀ k, r2 ∅ k = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {Γ_star : Matrix.HermFrobenius (Fin M)} (hΓ_mem : Γ_star ∈ transmitCovSet M)
    {r_star : ℝ} (hr_eq : r_star = perfMaxRate ξ₀ h r2 ε Γ_star) (hr_pos : 0 < r_star)
    (hsep : ∀ k : Fin K, phaseOneRate ξ₀ (h k) Γ_star ≠ r_star) :
    ProblemFeasible (perfAvgSuccessProbWith ξ₀ h r2) ε r_star Γ_star ∧
      ∃ δ > 0, ∀ (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)),
        |r - r_star| < δ → ‖Γ - Γ_star‖ < δ →
        ProblemFeasible (perfAvgSuccessProbWith ξ₀ h r2) ε r Γ →
        halfDuplexRate r ≤ halfDuplexRate r_star := by
  have hcov : IsTransmitCov Γ_star := (mem_transmitCovSet_iff Γ_star).mp hΓ_mem
  have hpsd : Γ_star.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hcov).1
  have hr_feas : 1 - ε ≤ perfAvgSuccessProbWith ξ₀ h r2 r_star Γ_star :=
    hr_eq ▸ (perfAvgSuccessProbWith_perfMaxRate_ge hK hξ₀ h hr2_empty hε₀ hε₁ hpsd).2
  exact ⟨(problemFeasible_def _ _ _ _).mpr ⟨hr_pos, hcov, hr_feas⟩,
    perfMaxRate_local_max_of_phaseOne_ne hξ₀ h r2 ε hpsd hr_eq hr_pos hsep⟩

end D2DMAMAlgorithm

/-! ### 4. Non-Degenerate Perfect-CSIT Local-Maximum Witness ($M = 2, K = 3$) -/

section Witness

private lemma quadForm_coord0 {Γ : Matrix.HermFrobenius (Fin 2)} (c : ℝ) :
    quadForm Γ (WithLp.toLp 2 ![(c : ℂ), 0]) = c ^ 2 * (Γ.toMatrix 0 0).re := by
  rw [quadForm_eq_re_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, map_zero, mul_zero, zero_mul, add_zero]
  have hmul : (c : ℂ) * ((Γ.toMatrix 0 0) * (c : ℂ)) = ((c ^ 2 : ℝ) : ℂ) * Γ.toMatrix 0 0 := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

private lemma quadForm_coord1 {Γ : Matrix.HermFrobenius (Fin 2)} (c : ℝ) :
    quadForm Γ (WithLp.toLp 2 ![0, (c : ℂ)]) = c ^ 2 * (Γ.toMatrix 1 1).re := by
  rw [quadForm_eq_re_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, map_zero, mul_zero, zero_mul, zero_add]
  have hmul : (c : ℂ) * ((Γ.toMatrix 1 1) * (c : ℂ)) = ((c ^ 2 : ℝ) : ℂ) * Γ.toMatrix 1 1 := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

private lemma diag_nonneg_and_sum_le_one {Γ : Matrix.HermFrobenius (Fin 2)}
    (hΓ : IsTransmitCov Γ) :
    0 ≤ (Γ.toMatrix 0 0).re ∧ 0 ≤ (Γ.toMatrix 1 1).re ∧
      (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re ≤ 1 := by
  rcases (isTransmitCov_iff Γ).mp hΓ with ⟨hpsd, htr⟩
  have hsum : (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re = hermTrace Γ := by
    rw [hermTrace_def, Matrix.trace, Fin.sum_univ_two]; simp
  exact ⟨(RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1,
    (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1, hsum ▸ htr⟩

/-- Concrete $M = 2$ antenna, $K = 3$ UE perfect-CSIT network witness with zero outage
($\epsilon = 0$), coherent `phaseTwoRate` satisfying `MonotonePhaseTwo`, strict multicast-rate
gain over the single-phase `multicastCapacity`, stationary convergence at $n = 2$, strict
Phase-1 threshold separation (`∀ k, phaseOneRate ≠ r*`), and genuine Euclidean/Frobenius local
optimality. -/
theorem exists_perfectCSIT_localMax_witness :
    ∃ (ξ₀ : ℝ) (ξ : Fin 3 → ℝ) (h : Fin 3 → EuclideanSpace ℂ (Fin 2))
      (hd2d : Fin 3 → Fin 3 → ℂ) (ε : ℝ) (n : ℕ),
      0 < ξ₀ ∧ (∀ j, 0 < ξ j) ∧ ε = 0 ∧ 1 ≤ n ∧
      MonotonePhaseTwo (phaseTwoRate ξ hd2d) ∧
      d2dMamState ξ₀ h (phaseTwoRate ξ hd2d) ε (n + 1) =
        d2dMamState ξ₀ h (phaseTwoRate ξ hd2d) ε n ∧
      d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε (n + 1) =
        d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n ∧
      multicastCapacity ξ₀ h (by decide) <
        d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n ∧
      (∀ k : Fin 3, phaseOneRate ξ₀ (h k)
        (d2dMamCov ξ₀ h (phaseTwoRate ξ hd2d) ε n) ≠
          d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n) ∧
      ProblemFeasible (perfAvgSuccessProb ξ₀ h ξ hd2d) ε
        (d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n)
        (d2dMamCov ξ₀ h (phaseTwoRate ξ hd2d) ε n) ∧
      ∃ δ > 0, ∀ (r : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)),
        |r - d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n| < δ →
        ‖Γ - d2dMamCov ξ₀ h (phaseTwoRate ξ hd2d) ε n‖ < δ →
        ProblemFeasible (perfAvgSuccessProb ξ₀ h ξ hd2d) ε r Γ →
        halfDuplexRate r ≤ halfDuplexRate (d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n) := by
  let h : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![(3 : ℂ), 0],
      WithLp.toLp 2 ![(1 / 2 : ℂ), 0],
      WithLp.toLp 2 ![0, (1 / 2 : ℂ)]]
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let hd2d : Fin 3 → Fin 3 → ℂ := fun j k ↦ if j = 0 ∧ k ≠ 0 then 1 else 0
  let r2 := phaseTwoRate ξ hd2d
  have hK : 0 < 3 := by decide
  have hξ₀ : (0 : ℝ) ≤ 1 := zero_le_one
  have hr2_empty : ∀ k : Fin 3, r2 ∅ k = 0 := phaseTwoRate_empty ξ hd2d
  have hr2_mono : MonotonePhaseTwo r2 :=
    monotonePhaseTwo_phaseTwoRate_of_nonneg_re ξ fun j k ↦ by
      dsimp [hd2d]; split_ifs <;> simp
  have hq0 (Γ : Matrix.HermFrobenius (Fin 2)) :
      quadForm Γ (h 0) = 9 * (Γ.toMatrix 0 0).re := by
    have ht := quadForm_coord0 (Γ := Γ) 3; norm_num at ht; simpa [h] using ht
  have hq1 (Γ : Matrix.HermFrobenius (Fin 2)) :
      quadForm Γ (h 1) = (1 / 4 : ℝ) * (Γ.toMatrix 0 0).re := by
    have ht := quadForm_coord0 (Γ := Γ) (1 / 2 : ℝ); norm_num at ht; simpa [h] using ht
  have hq2 (Γ : Matrix.HermFrobenius (Fin 2)) :
      quadForm Γ (h 2) = (1 / 4 : ℝ) * (Γ.toMatrix 1 1).re := by
    have ht := quadForm_coord1 (Γ := Γ) (1 / 2 : ℝ); norm_num at ht; simpa [h] using ht
  let Γ_half : Matrix.HermFrobenius (Fin 2) :=
    ((1 / 2 : ℝ) : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  have hΓ_half_cov : IsTransmitCov Γ_half := by
    rw [isTransmitCov_iff]
    refine ⟨?_, ?_⟩
    · dsimp [Γ_half]
      rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · dsimp [Γ_half]
      rw [hermTrace_smul, hermTrace_def, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
        Matrix.trace_one, Fintype.card_fin]
      norm_num
  have huniv : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  have hmin_le_eighth (Γ : Matrix.HermFrobenius (Fin 2)) (hΓ : IsTransmitCov Γ) :
      subsetMinQuadForm h Finset.univ huniv Γ ≤ 1 / 8 := by
    obtain ⟨_, _, htr_le⟩ := diag_nonneg_and_sum_le_one hΓ
    have hm1 := (subsetMinQuadForm_le h huniv Γ (Finset.mem_univ 1)).trans_eq (hq1 Γ)
    have hm2 := (subsetMinQuadForm_le h huniv Γ (Finset.mem_univ 2)).trans_eq (hq2 Γ)
    linarith
  have hmin_half : subsetMinQuadForm h Finset.univ huniv Γ_half = 1 / 8 := by
    have hd0 : (Γ_half.toMatrix 0 0).re = 1 / 2 := by
      simp [Γ_half, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    have hd1 : (Γ_half.toMatrix 1 1).re = 1 / 2 := by
      simp [Γ_half, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    apply le_antisymm (hmin_le_eighth Γ_half hΓ_half_cov)
    rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
    intro k _
    fin_cases k
    · change 1 / 8 ≤ quadForm Γ_half (h 0); rw [hq0 Γ_half, hd0]; norm_num
    · change 1 / 8 ≤ quadForm Γ_half (h 1); rw [hq1 Γ_half, hd0]; norm_num
    · change 1 / 8 ≤ quadForm Γ_half (h 2); rw [hq2 Γ_half, hd1]; norm_num
  have hcap_lt_one : multicastCapacity 1 h hK < 1 := by
    rw [multicastCapacity_eq_logb hξ₀ h hK]
    have hne_cov : (transmitCovSet 2).Nonempty :=
      ⟨0, (mem_transmitCovSet_iff 0).mpr isTransmitCov_zero⟩
    have hsup : sSup ((subsetMinQuadForm h Finset.univ huniv) '' transmitCovSet 2) = 1 / 8 :=
      le_antisymm
        (csSup_le (Set.Nonempty.image _ hne_cov) fun _ ⟨Γ', hΓ', hq⟩ ↦
          hq ▸ hmin_le_eighth Γ' ((mem_transmitCovSet_iff Γ').mp hΓ'))
        (hmin_half ▸ le_csSup (isCompact_transmitCovSet 2 |>.image
          (continuous_subsetMinQuadForm h Finset.univ huniv)).bddAbove
          ⟨Γ_half, (mem_transmitCovSet_iff Γ_half).mpr hΓ_half_cov, rfl⟩)
    rw [hsup, one_mul, show (1 + 1 / 8 : ℝ) = 9 / 8 by norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hr2_eq_one_of_mem {U : Finset (Fin 3)} (h0U : (0 : Fin 3) ∈ U) {k : Fin 3}
      (hk0 : k ≠ 0) : r2 U k = 1 := by
    dsimp [r2]; rw [phaseTwoRate_def]
    have hmem : (0 : Fin 3) ∈ U.erase k := Finset.mem_erase.mpr ⟨Ne.symm hk0, h0U⟩
    have hsum1 : ∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [ξ, hd2d, hk0]
      · intro j _ hj0; simp [hd2d, hj0]
      · intro hn; exact (hn hmem).elim
    rw [hsum1, norm_one, one_pow, show (1 + 1 : ℝ) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
  have hr2_le_one (U : Finset (Fin 3)) (k : Fin 3) : r2 U k ≤ 1 := by
    by_cases hk0 : k = 0
    · subst hk0; dsimp [r2]; rw [phaseTwoRate_def]
      have hsum0 : ∑ j ∈ U.erase 0, (Real.sqrt (ξ j) : ℂ) * hd2d j 0 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hd2d]
      rw [hsum0]; norm_num
    · by_cases h0U : (0 : Fin 3) ∈ U
      · exact (hr2_eq_one_of_mem h0U hk0).le
      · dsimp [r2]; rw [phaseTwoRate_def]
        have hsum0 : ∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj0 : j ≠ 0 := fun heq ↦ h0U (heq ▸ Finset.mem_of_mem_erase hj)
            simp [hd2d, hj0]
        rw [hsum0]; norm_num
  have hperfMax_eq_one {Γ : Matrix.HermFrobenius (Fin 2)} (hΓ : IsTransmitCov Γ)
      (hp0 : 1 < phaseOneRate 1 (h 0) Γ)
      (hp1 : phaseOneRate 1 (h 1) Γ < 1)
      (hp2 : phaseOneRate 1 (h 2) Γ < 1) :
      perfMaxRate 1 h r2 0 Γ = 1 ∧ decodedSet 1 h 1 Γ = {0} := by
    have hpsd : Γ.toMatrix.PosSemidef := ((isTransmitCov_iff Γ).mp hΓ).1
    have hdec1 : decodedSet 1 h 1 Γ = {0} := by
      ext k; rw [mem_decodedSet_iff, Finset.mem_singleton]
      fin_cases k
      · change 1 ≤ phaseOneRate 1 (h 0) Γ ↔ (0 : Fin 3) = 0; simp [hp0.le]
      · change 1 ≤ phaseOneRate 1 (h 1) Γ ↔ (1 : Fin 3) = 0; simp [not_le.mpr hp1]
      · change 1 ≤ phaseOneRate 1 (h 2) Γ ↔ (2 : Fin 3) = 0; simp [not_le.mpr hp2]
    have hfeas1 : 1 - (0 : ℝ) ≤ perfAvgSuccessProbWith 1 h r2 1 Γ := by
      rw [perfAvgSuccessProbWith_eq_card_decoded hK, hdec1]
      have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
          (1 : ℝ) ≤ phaseOneRate 1 (h k) Γ ∨ 1 ≤ r2 {0} k) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases k
        · exact Or.inl hp0.le
        · exact Or.inr (hr2_eq_one_of_mem (Finset.mem_singleton_self 0) (by decide)).ge
        · exact Or.inr (hr2_eq_one_of_mem (Finset.mem_singleton_self 0) (by decide)).ge
      rw [hfilt]; norm_num
    have hmax_le : perfMaxRate 1 h r2 0 Γ ≤ 1 := by
      rw [perfMaxRate_def]
      refine csSup_le ⟨0, le_rfl, ?_⟩ fun r ⟨_, hr_feas⟩ ↦ ?_
      · rw [perfAvgSuccessProbWith_zero hK hξ₀ h r2 hpsd]; norm_num
      · by_contra! hgt
        rw [perfAvgSuccessProbWith_eq_card_decoded hK] at hr_feas
        let F := Finset.univ.filter (fun k : Fin 3 ↦
          r ≤ phaseOneRate 1 (h k) Γ ∨ r ≤ r2 (decodedSet 1 h r Γ) k)
        have h1_not : (1 : Fin 3) ∉ F := by
          dsimp [F]; rw [Finset.mem_filter]
          rintro ⟨_, hA | hB⟩
          · linarith
          · linarith [hr2_le_one (decodedSet 1 h r Γ) 1]
        have hlt : F.card < (Finset.univ : Finset (Fin 3)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ F, fun heq ↦ h1_not (heq ▸ Finset.mem_univ (1 : Fin 3))⟩)
        rw [Finset.card_fin] at hlt
        have hle2 : F.card ≤ 2 := by omega
        have hcast : (F.card : ℝ) ≤ 2 := by exact_mod_cast hle2
        change 1 - 0 ≤ 1 / (3 : ℝ) * (F.card : ℝ) at hr_feas
        linarith
    exact ⟨le_antisymm hmax_le (le_perfMaxRate hK hξ₀ h hr2_empty zero_lt_one hpsd
      zero_le_one hfeas1), hdec1⟩
  let Γ₁ := d2dMamCov 1 h r2 0 1
  have hΓ₁_cov : IsTransmitCov Γ₁ := isTransmitCov_d2dMamCov 1 h r2 0 1
  have hΓ₁_diag : (Γ₁.toMatrix 0 0).re = 1 / 2 ∧ (Γ₁.toMatrix 1 1).re = 1 / 2 := by
    obtain ⟨_, _, htr_le⟩ := diag_nonneg_and_sum_le_one hΓ₁_cov
    have hmax1 : subsetMinQuadForm h Finset.univ huniv Γ_half ≤
        subsetMinQuadForm h Finset.univ huniv Γ₁ := by
      have hm := mamCov_isMaxOn h (d2dMamState 1 h r2 0 0)
        (d2dMamState_nonempty hK hξ₀ h hr2_empty le_rfl zero_lt_one 0)
        ((mem_transmitCovSet_iff Γ_half).mpr hΓ_half_cov)
      rwa [← d2dMamCov_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 0] at hm
    rw [hmin_half] at hmax1
    have hm1 := (subsetMinQuadForm_le h huniv Γ₁ (Finset.mem_univ 1)).trans_eq (hq1 Γ₁)
    have hm2 := (subsetMinQuadForm_le h huniv Γ₁ (Finset.mem_univ 2)).trans_eq (hq2 Γ₁)
    exact ⟨by linarith, by linarith⟩
  have hp0_Γ₁ : 1 < phaseOneRate 1 (h 0) Γ₁ := by
    rw [phaseOneRate_def, hq0 Γ₁, hΓ₁_diag.1, one_mul,
      show (1 + 9 * (1 / 2) : ℝ) = 11 / 2 by ring,
      Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hp1_Γ₁ : phaseOneRate 1 (h 1) Γ₁ < 1 := by
    rw [phaseOneRate_def, hq1 Γ₁, hΓ₁_diag.1, one_mul,
      show (1 + 1 / 4 * (1 / 2) : ℝ) = 9 / 8 by ring,
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hp2_Γ₁ : phaseOneRate 1 (h 2) Γ₁ < 1 := by
    rw [phaseOneRate_def, hq2 Γ₁, hΓ₁_diag.2, one_mul,
      show (1 + 1 / 4 * (1 / 2) : ℝ) = 9 / 8 by ring,
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  obtain ⟨hr₁_eq, hU₁_dec⟩ := hperfMax_eq_one hΓ₁_cov hp0_Γ₁ hp1_Γ₁ hp2_Γ₁
  have hd2d_r1 : d2dMamRate 1 h r2 0 1 = 1 :=
    (d2dMamRate_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 0).trans hr₁_eq
  have hd2d_U1 : d2dMamState 1 h r2 0 1 = {0} := by
    rw [d2dMamState_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 0, hd2d_r1]; exact hU₁_dec
  let Γ₂ := d2dMamCov 1 h r2 0 2
  have hΓ₂_cov : IsTransmitCov Γ₂ := isTransmitCov_d2dMamCov 1 h r2 0 2
  have hΓ₂_diag : (Γ₂.toMatrix 0 0).re = 1 ∧ (Γ₂.toMatrix 1 1).re = 0 := by
    obtain ⟨_, h1_nn, htr_le⟩ := diag_nonneg_and_sum_le_one hΓ₂_cov
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he0_cov : IsTransmitCov (Matrix.HermFrobenius.outerSelf e0) := by
      refine isTransmitCov_outerSelf ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
    have hUn1 := d2dMamState_nonempty hK hξ₀ h hr2_empty le_rfl zero_lt_one 1
    have hmax2 : subsetMinQuadForm h (d2dMamState 1 h r2 0 1) hUn1
        (Matrix.HermFrobenius.outerSelf e0) ≤
        subsetMinQuadForm h (d2dMamState 1 h r2 0 1) hUn1 Γ₂ := by
      have hm := mamCov_isMaxOn h (d2dMamState 1 h r2 0 1) hUn1
        ((mem_transmitCovSet_iff _).mpr he0_cov)
      rwa [← d2dMamCov_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 1] at hm
    have h0_mem : (0 : Fin 3) ∈ d2dMamState 1 h r2 0 1 := by simp [hd2d_U1]
    have hlhs : subsetMinQuadForm h (d2dMamState 1 h r2 0 1) hUn1
        (Matrix.HermFrobenius.outerSelf e0) = 9 := by
      have heq : subsetMinQuadForm h (d2dMamState 1 h r2 0 1) hUn1
          (Matrix.HermFrobenius.outerSelf e0) =
          quadForm (Matrix.HermFrobenius.outerSelf e0) (h 0) := by
        apply le_antisymm (subsetMinQuadForm_le h hUn1 _ h0_mem)
        rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
        intro k hk; rw [hd2d_U1, Finset.mem_singleton] at hk; rw [hk]
      rw [heq, hq0]; simp [e0, Matrix.HermFrobenius.toMatrix_outerSelf]
    have hrhs := (subsetMinQuadForm_le h hUn1 Γ₂ h0_mem).trans_eq (hq0 Γ₂)
    rw [hlhs] at hmax2
    exact ⟨by linarith, by linarith⟩
  have hp0_Γ₂ : 1 < phaseOneRate 1 (h 0) Γ₂ := by
    rw [phaseOneRate_def, hq0 Γ₂, hΓ₂_diag.1, mul_one, one_mul,
      show (1 + 9 : ℝ) = 10 by norm_num,
      Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hp1_Γ₂ : phaseOneRate 1 (h 1) Γ₂ < 1 := by
    rw [phaseOneRate_def, hq1 Γ₂, hΓ₂_diag.1, mul_one, one_mul,
      show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num,
      Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  have hp2_Γ₂ : phaseOneRate 1 (h 2) Γ₂ < 1 := by
    rw [phaseOneRate_def, hq2 Γ₂, hΓ₂_diag.2, mul_zero, mul_zero, add_zero, Real.logb_one]
    exact zero_lt_one
  obtain ⟨hr₂_eq, hU₂_dec⟩ := hperfMax_eq_one hΓ₂_cov hp0_Γ₂ hp1_Γ₂ hp2_Γ₂
  have hd2d_r2 : d2dMamRate 1 h r2 0 2 = 1 :=
    (d2dMamRate_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 1).trans hr₂_eq
  have hd2d_U2 : d2dMamState 1 h r2 0 2 = {0} := by
    rw [d2dMamState_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 1, hd2d_r2]; exact hU₂_dec
  have hU21 : d2dMamState 1 h r2 0 2 = d2dMamState 1 h r2 0 1 := hd2d_U2.trans hd2d_U1.symm
  have hU_fix : d2dMamState 1 h r2 0 3 = d2dMamState 1 h r2 0 2 := by
    rw [d2dMamState_succ_def 1 h r2 0 2, hU21, ← d2dMamState_succ_def 1 h r2 0 1]
    exact hU21
  have hr_fix : d2dMamRate 1 h r2 0 3 = d2dMamRate 1 h r2 0 2 :=
    (d2dMamRate_eq_of_d2dMamState_eq 1 h r2 0 hU21).2
  have hsep_Γ₂ : ∀ k : Fin 3, phaseOneRate 1 (h k) Γ₂ ≠ d2dMamRate 1 h r2 0 2 := by
    rw [hd2d_r2]; intro k; fin_cases k
    · exact hp0_Γ₂.ne'
    · exact hp1_Γ₂.ne
    · exact hp2_Γ₂.ne
  obtain ⟨hfeas_Γ₂, hloc_Γ₂⟩ := d2dMam_isLocalMax_of_phaseOne_ne hK hξ₀ h hr2_empty
    le_rfl zero_lt_one ((mem_transmitCovSet_iff Γ₂).mpr hΓ₂_cov)
    (d2dMamRate_succ hK hξ₀ h hr2_empty le_rfl zero_lt_one 1)
    (hd2d_r2.symm ▸ zero_lt_one) hsep_Γ₂
  exact ⟨1, ξ, h, hd2d, 0, 2, zero_lt_one, fun _ ↦ zero_lt_one, rfl, by decide, hr2_mono,
    hU_fix, hr_fix, hd2d_r2.symm ▸ hcap_lt_one, hsep_Γ₂, hfeas_Γ₂, hloc_Γ₂⟩

end Witness

end Papers.arxiv_2102_01624
