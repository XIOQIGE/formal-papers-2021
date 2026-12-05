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

public import Papers.arxiv_2102_01624.DeterministicEquivalent
public import Papers.arxiv_2102_01624.StatisticalAsymptotics
public import Papers.arxiv_2102_01624.TopologicalCSIT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Source Discrepancy Counterexamples (`arXiv:2102.01624v1`)

Genuine-carrier formal counterexamples documenting discrepancies 1–2 in `arXiv:2102.01624v1`
(`main.tex`), verified under standard Lean axioms (companion
counterexamples for discrepancies 3 and 4–6 live in
`Papers/arxiv-2102.01624/ErrataAlgorithm.lean` and
`Papers/arxiv-2102.01624/ErrataAsymptotics.lean`):

1. **Eq. `\eqref{eq:Prob_ph2J}` (`main.tex:261-263`)** *(proved in this module)*: missing Phase-1
   relay gating `statZ1 ... j`, un-rooted power coefficients `ξ j` in place of `Real.sqrt (ξ j)`,
   and reversed channel subscripts `h_{kj}`.
2. **Lemma 1 (`\label{lem:baseline}`, `main.tex:313-326`)** *(proved in this module)*: rank-1 ULA
   channel covariance mismatch, Jensen's inequality reversal in `\eqref{eq:lem1_proof1}`, and
   suboptimality of `topGainFinset` without channel exchangeability.
3. **Algorithm 1 `(S.2)` & Theorem 1 (`\label{thm:alg1}`, `main.tex:354-398`)** *(proved in
   `ErrataAlgorithm.lean`)*: empty exact equality set in `(S.2)` for finite `K`, non-monotonicity
   and non-termination without `MonotonePhaseTwo`, and failure of local optimality at a boundary
   fixed point without Phase-1 threshold separation.
4. **Proposition 1 (`\label{eq:pjoint2}`, `main.tex:404-418`) & `\eqref{eq:e1_deter}`
   (`main.tex:510-511`)** *(proved in `ErrataAsymptotics.lean`)*: divergence without dense-network
   regularity (`inProb` and in mean) and the denominator subscript typo in `\eqref{eq:e1_deter}`.
5. **Section 4.3 (`\eqref{eq:gamma_jkworst}`, `\eqref{eq:r_lower}`, and proportional scaling,
   `main.tex:550-568`)** *(proved in `ErrataAsymptotics.lean`)*: failure of `(2 * R_min)^(-α)`
   D2D pathloss upper bound, missing half-duplex `1 / 2` factor in `\eqref{eq:r_lower}`, and
   uniform constant boundedness in the proportional `M = K / c` regime.
6. **Eq. `\eqref{eq:P_2_topol}` (`main.tex:595-599`)** *(proved in `ErrataAsymptotics.lean`)*:
   strict gap between coherent `topoPhaseTwoCoherentProb` and non-coherent `topoPhaseTwoProb`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
  Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2102_01624

/-! ### 1. Discrepancies in the Unedited Joint Success Expression (`\eqref{eq:Prob_ph2J}`) -/

section Erratum1

/-- Verbatim unedited joint success probability expression from Section 2.5(b) (`main.tex:262`),
omitting the Phase-1 relay indicator `statZ1 ... j`, omitting the square root on `ξ j`, and
transposing the D2D channel indices to `(k, j)`. -/
noncomputable def uneditedJointSuccessProb {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  ∫ η_dir, ∏ k : Fin K, (stdComplexGaussianMeasure (Fin K × Fin K)).real
      {η_d2d : Fin K × Fin K → ℂ |
        r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
          Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
            (ξ j : ℂ) * d2dChannel (η_d2d (k, j)) (γd2d k j)‖ ^ 2)}
    ∂stdComplexGaussianMeasure (Fin K)

/-- Unedited variant isolating only the missing `statZ1` relay gating while retaining
`Real.sqrt (ξ j)` and `(j, k)` channel indexing. -/
noncomputable def uneditedJointSuccessProbNoGate {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  ∫ η_dir, ∏ k : Fin K, (stdComplexGaussianMeasure (Fin K × Fin K)).real
      {η_d2d : Fin K × Fin K → ℂ |
        r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
          Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
            (Real.sqrt (ξ j) : ℂ) * d2dChannel (η_d2d (j, k)) (γd2d j k)‖ ^ 2)}
    ∂stdComplexGaussianMeasure (Fin K)

/-- Unedited variant isolating only the un-rooted transmit power `ξ j` while retaining
`statZ1` relay gating and `(j, k)` channel indexing. -/
noncomputable def uneditedJointSuccessProbNoSqrt {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  ∫ η_dir, ∏ k : Fin K, (stdComplexGaussianMeasure (Fin K × Fin K)).real
      {η_d2d : Fin K × Fin K → ℂ |
        r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
          Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
            (statZ1 ξ₀ γ aGa r η_dir j : ℂ) * (ξ j : ℂ) *
              d2dChannel (η_d2d (j, k)) (γd2d j k)‖ ^ 2)}
    ∂stdComplexGaussianMeasure (Fin K)

private lemma expMeasure_one_real_Ici_err {c : ℝ} (hc : 0 ≤ c) :
    (expMeasure 1).real (Ici c) = Real.exp (-c) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := nullSingletonClass_expMeasure 1
  have hsub : Ici c ⊆ Ioi c ∪ {c} := fun x hx ↦ hx.eq_or_lt.elim (fun h ↦ Or.inr h.symm) Or.inl
  have hle : (expMeasure 1).real (Ici c) ≤ (expMeasure 1).real (Ioi c) := by
    calc (expMeasure 1).real (Ici c)
        ≤ (expMeasure 1).real (Ioi c ∪ {c}) := measureReal_mono hsub
      _ ≤ (expMeasure 1).real (Ioi c) + (expMeasure 1).real {c} := measureReal_union_le _ _
      _ = (expMeasure 1).real (Ioi c) := by
            rw [measureReal_def, measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  have h01 : (expMeasure 1).real (Ici c) = (expMeasure 1).real (Ioi c) :=
    le_antisymm hle (measureReal_mono Ioi_subset_Ici_self)
  rw [h01, measureReal_Ioi_expMeasure zero_lt_one c, ite_eq_left hc, one_mul]

private lemma linear_comb_gaussian_prob_eq {K : ℕ} (S : Finset (Fin K × Fin K))
    (w : Fin K × Fin K → ℝ) {r : ℝ} (hr : 0 < r) :
    (stdComplexGaussianMeasure (Fin K × Fin K)).real
        {η_d2d : Fin K × Fin K → ℂ |
          r ≤ Real.logb 2 (1 + ‖∑ p ∈ S, (w p : ℂ) * η_d2d p‖ ^ 2)} =
      if ∑ p ∈ S, w p ^ 2 ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / ∑ p ∈ S, w p ^ 2)) := by
  let L : Matrix (Fin 1) (Fin K × Fin K) ℂ := fun _ p ↦ if p ∈ S then (w p : ℂ) else 0
  let v : ℝ := ∑ p ∈ S, w p ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL_mulVec (η : Fin K × Fin K → ℂ) : (L *ᵥ η) 0 = ∑ p ∈ S, (w p : ℂ) * η p := by
    rw [Matrix.mulVec, dotProduct]
    have heq : (∑ p : Fin K × Fin K, L 0 p * η p) =
        ∑ p : Fin K × Fin K, if p ∈ S then (w p : ℂ) * η p else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [L]; split_ifs <;> simp
    rw [heq, ← Finset.sum_filter]
    congr 1; ext p; simp
  have hLLH : L * Lᴴ = Matrix.diagonal (fun _ : Fin 1 ↦ (v : ℂ)) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    have heq : (∑ p : Fin K × Fin K, L 0 p * Lᴴ p 0) =
        ∑ p : Fin K × Fin K, if p ∈ S then ((w p ^ 2 : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.conjTranspose_apply]; dsimp [L]; split_ifs
      · simp [Complex.conj_ofReal, sq]
      · simp
    rw [heq, ← Finset.sum_filter, show Finset.univ.filter (· ∈ S) = S by ext p; simp]
    simp [v]
  let ν := properComplexGaussianMeasure 0 (Matrix.diagonal (fun _ : Fin 1 ↦ (v : ℂ)))
  have hdiag_psd : (Matrix.diagonal (fun _ : Fin 1 ↦ (v : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun _ ↦ RCLike.nonneg_iff.mpr ⟨by simp [hv_nn], by simp⟩
  have hmap_L : (stdComplexGaussianMeasure (Fin K × Fin K)).map (fun η ↦ L *ᵥ η) = ν := by
    rw [stdComplexGaussianMeasure_def]
    simpa [ν, hLLH] using map_affine_properComplexGaussianMeasure (0 : Fin K × Fin K → ℂ)
      (Matrix.PosSemidef.one : (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ).PosSemidef) L 0
  have hL_meas : Measurable (fun η : Fin K × Fin K → ℂ ↦ L *ᵥ η) :=
    Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul (measurable_pi_apply p)
  have hset_pre : {η : Fin K × Fin K → ℂ |
        r ≤ Real.logb 2 (1 + ‖∑ p ∈ S, (w p : ℂ) * η p‖ ^ 2)} =
      (fun η ↦ L *ᵥ η) ⁻¹' {z : Fin 1 → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z 0‖ ^ 2} := by
    ext η; simp only [mem_ofPred_eq, mem_preimage, hL_mulVec]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact sub_le_iff_le_add'.symm
  have hS_meas : MeasurableSet {z : Fin 1 → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z 0‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hlaw : ν.map (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) = (expMeasure 1).map (fun x ↦ v * x) := by
    simpa [ν, Complex.ofReal_re] using
      map_norm_sq_sub_eval_properComplexGaussianMeasure (ι := Fin 1) 0 hdiag_psd 0
  have hthresh : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  rw [hset_pre, ← map_measureReal_apply hL_meas hS_meas, hmap_L,
    show {z : Fin 1 → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z 0‖ ^ 2} =
      (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) ⁻¹' Ici ((2 : ℝ) ^ r - 1) from rfl,
    ← map_measureReal_apply (by fun_prop) measurableSet_Ici, hlaw]
  by_cases hv0 : v ≤ 0
  · rw [ite_eq_left hv0, show (expMeasure 1).map (fun x ↦ v * x) = Measure.dirac 0 by
      simp [le_antisymm hv0 hv_nn], measureReal_def,
      Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_notMem (not_le.mpr hthresh)]
    simp
  · have hv_pos : 0 < v := lt_of_not_ge hv0
    rw [ite_eq_right hv0, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      show (fun x : ℝ ↦ v * x) ⁻¹' Ici ((2 : ℝ) ^ r - 1) = Ici (((2 : ℝ) ^ r - 1) / v) by
        ext x; simp only [mem_preimage, mem_Ici]; rw [div_le_iff₀ hv_pos, mul_comm]]
    exact expMeasure_one_real_Ici_err (div_nonneg hthresh.le hv_pos.le)

private lemma cond_factor_prob_eq {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, 0 ≤ γd2d j k)
    (c : Fin K → ℝ) {r : ℝ} (hr : 0 < r) (η_dir : Fin K → ℂ) (k : Fin K) :
    (stdComplexGaussianMeasure (Fin K × Fin K)).real
        {η_d2d : Fin K × Fin K → ℂ |
          r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
            Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
              (c j : ℂ) * d2dChannel (η_d2d (j, k)) (γd2d j k)‖ ^ 2)} =
      if k ∈ statRelaySet ξ₀ γ aGa r η_dir then 1
      else if ∑ j ∈ Finset.univ.erase k, γd2d j k * c j ^ 2 ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / ∑ j ∈ Finset.univ.erase k, γd2d j k * c j ^ 2)) := by
  by_cases hk : k ∈ statRelaySet ξ₀ γ aGa r η_dir
  · rw [ite_eq_left hk]
    have hz : statZ1 ξ₀ γ aGa r η_dir k = 1 := by simp [statZ1_eq_ite_mem_statRelaySet, hk]
    have huniv : {η_d2d : Fin K × Fin K → ℂ |
        r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
          Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
            (c j : ℂ) * d2dChannel (η_d2d (j, k)) (γd2d j k)‖ ^ 2)} = Set.univ := by
      ext η_d2d; simp only [hz, sub_self, mul_zero, mem_ofPred_eq, mem_univ, iff_true]
      exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  · rw [ite_eq_right hk]
    have hz : statZ1 ξ₀ γ aGa r η_dir k = 0 := by simp [statZ1_eq_ite_mem_statRelaySet, hk]
    simp only [hz, sub_zero, mul_one]
    let S : Finset (Fin K × Fin K) := (Finset.univ.erase k).image (fun j ↦ (j, k))
    let w : Fin K × Fin K → ℝ := fun p ↦ c p.1 * Real.sqrt (γd2d p.1 p.2)
    have hsum_eq (η_d2d : Fin K × Fin K → ℂ) :
        (∑ j ∈ Finset.univ.erase k, (c j : ℂ) * d2dChannel (η_d2d (j, k)) (γd2d j k)) =
          ∑ p ∈ S, (w p : ℂ) * η_d2d p := by
      dsimp [S]; rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, d2dChannel_def]; ring
    have hw_sq : (∑ p ∈ S, w p ^ 2) = ∑ j ∈ Finset.univ.erase k, γd2d j k * c j ^ 2 := by
      dsimp [S]; rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w]; rw [mul_pow, Real.sq_sqrt (hγd2d j k)]; ring
    simp_rw [hsum_eq]
    rw [linear_comb_gaussian_prob_eq S w hr, hw_sq]

private lemma cond_factor_prob_swap_eq {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    {γd2d : Fin K → Fin K → ℝ} (hγd2d : ∀ j k, 0 ≤ γd2d j k)
    (c : Fin K → ℝ) {r : ℝ} (hr : 0 < r) (η_dir : Fin K → ℂ) (k : Fin K) :
    (stdComplexGaussianMeasure (Fin K × Fin K)).real
        {η_d2d : Fin K × Fin K → ℂ |
          r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
            Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
              (c j : ℂ) * d2dChannel (η_d2d (k, j)) (γd2d k j)‖ ^ 2)} =
      if k ∈ statRelaySet ξ₀ γ aGa r η_dir then 1
      else if ∑ j ∈ Finset.univ.erase k, γd2d k j * c j ^ 2 ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / ∑ j ∈ Finset.univ.erase k, γd2d k j * c j ^ 2)) := by
  by_cases hk : k ∈ statRelaySet ξ₀ γ aGa r η_dir
  · rw [ite_eq_left hk]
    have hz : statZ1 ξ₀ γ aGa r η_dir k = 1 := by simp [statZ1_eq_ite_mem_statRelaySet, hk]
    have huniv : {η_d2d : Fin K × Fin K → ℂ |
        r * (1 - statZ1 ξ₀ γ aGa r η_dir k) ≤
          Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
            (c j : ℂ) * d2dChannel (η_d2d (k, j)) (γd2d k j)‖ ^ 2)} = Set.univ := by
      ext η_d2d; simp only [hz, sub_self, mul_zero, mem_ofPred_eq, mem_univ, iff_true]
      exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  · rw [ite_eq_right hk]
    have hz : statZ1 ξ₀ γ aGa r η_dir k = 0 := by simp [statZ1_eq_ite_mem_statRelaySet, hk]
    simp only [hz, sub_zero, mul_one]
    let S : Finset (Fin K × Fin K) := (Finset.univ.erase k).image (fun j ↦ (k, j))
    let w : Fin K × Fin K → ℝ := fun p ↦ c p.2 * Real.sqrt (γd2d p.1 p.2)
    have hsum_eq (η_d2d : Fin K × Fin K → ℂ) :
        (∑ j ∈ Finset.univ.erase k, (c j : ℂ) * d2dChannel (η_d2d (k, j)) (γd2d k j)) =
          ∑ p ∈ S, (w p : ℂ) * η_d2d p := by
      dsimp [S]; rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, d2dChannel_def]; ring
    have hw_sq : (∑ p ∈ S, w p ^ 2) = ∑ j ∈ Finset.univ.erase k, γd2d k j * c j ^ 2 := by
      dsimp [S]; rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w]; rw [mul_pow, Real.sq_sqrt (hγd2d k j)]; ring
    simp_rw [hsum_eq]
    rw [linear_comb_gaussian_prob_eq S w hr, hw_sq]

private lemma integrable_cond_prod_le_one {K : ℕ} (f : (Fin K → ℂ) → Fin K → ℝ)
    (hf_meas : ∀ k, Measurable (fun η ↦ f η k)) (hf_mem : ∀ η k, f η k ∈ Icc 0 1) :
    Integrable (fun η ↦ ∏ k : Fin K, f η k) (stdComplexGaussianMeasure (Fin K)) := by
  refine (integrable_const (1 : ℝ)).mono'
    (Finset.measurable_prod Finset.univ fun k _ ↦ hf_meas k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η ↦ ?_)
  have h0 : 0 ≤ ∏ k : Fin K, f η k := Finset.prod_nonneg fun k _ ↦ (hf_mem η k).1
  have h1 : ∏ k : Fin K, f η k ≤ 1 := Finset.prod_le_one₀ (fun k _ ↦ (hf_mem η k).1)
    fun k _ ↦ (hf_mem η k).2
  rw [Real.norm_of_nonneg h0]; exact h1

private lemma statRelaySet_empty_prob_pos {K : ℕ} {ξ₀ r : ℝ} (hξ₀ : 0 ≤ ξ₀) (hr : 0 < r)
    {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k) :
    0 < (stdComplexGaussianMeasure (Fin K)).real {η | statRelaySet ξ₀ γ aGa r η = ∅} := by
  let μ := stdComplexGaussianMeasure (Fin K)
  let T : Fin K → Set ℝ := fun _ ↦ {0}
  have hpre : {η : Fin K → ℂ | statRelaySet ξ₀ γ aGa r η = ∅} =
      ⋂ k ∈ (Finset.univ : Finset (Fin K)), (fun η ↦ statZ1 ξ₀ γ aGa r η k) ⁻¹' T k := by
    ext η; simp only [Finset.eq_empty_iff_forall_notMem, mem_statRelaySet_iff, mem_ofPred_eq,
      mem_iInter, mem_preimage, T, mem_singleton_iff, statZ1_def]
    exact forall_congr' fun k ↦ by
      by_cases h : r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) <;> simp [h]
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin K)), MeasurableSet (T k) := fun _ _ ↦
    measurableSet_singleton 0
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (iIndepFun_statZ1 ξ₀ γ aGa r))
    Finset.univ hmeas
  rw [measureReal_def, hpre, hind, ENNReal.toReal_prod]
  refine Finset.prod_pos fun k _ ↦ ?_
  have hcomp : (fun η ↦ statZ1 ξ₀ γ aGa r η k) ⁻¹' T k =
      {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)}ᶜ := by
    ext η; simp [T, statZ1_def]
  have hS_meas : MeasurableSet
      {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)} := by
    refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
  rw [hcomp, ← measureReal_def, measureReal_compl hS_meas,
    show (stdComplexGaussianMeasure (Fin K)).real univ = 1 by simp [measureReal_def],
    prob_phaseOne_ge_eq_statPhaseOneProb k hξ₀ (hγ k).le (ha k).le r,
    statPhaseOneProb_def, ite_eq_right (not_le.mpr hr)]
  split_ifs with hs
  · simp
  · push Not at hs
    have hlt : Real.exp (-((2 ^ r - 1) / (ξ₀ * γ k * aGa k))) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]
      exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)) hs
    linarith

private lemma statRelaySet_singleton_zero_prob_pos {K : ℕ} (hK : 1 < K) {ξ₀ r : ℝ} (hξ₀ : 0 < ξ₀)
    (hr : 0 < r) {γ aGa : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (ha : ∀ k, 0 < aGa k) :
    0 < (stdComplexGaussianMeasure (Fin K)).real
      {η | statRelaySet ξ₀ γ aGa r η = {⟨0, by omega⟩}} := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let T : Fin K → Set ℝ := fun k ↦ if k = k₀ then {1} else {0}
  have hpre : {η : Fin K → ℂ | statRelaySet ξ₀ γ aGa r η = {k₀}} =
      ⋂ k ∈ (Finset.univ : Finset (Fin K)), (fun η ↦ statZ1 ξ₀ γ aGa r η k) ⁻¹' T k := by
    ext η; simp only [Finset.ext_iff, Finset.mem_singleton, mem_statRelaySet_iff, mem_ofPred_eq,
      mem_iInter, Finset.mem_univ, true_implies, mem_preimage, T]
    exact forall_congr' fun k ↦ by
      by_cases hk : k = k₀
      · simp [hk, statZ1_def]
      · simp [hk, statZ1_def]
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin K)), MeasurableSet (T k) := fun k _ ↦ by
    dsimp [T]; split_ifs <;> exact measurableSet_singleton _
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (iIndepFun_statZ1 ξ₀ γ aGa r))
    Finset.univ hmeas
  rw [measureReal_def, hpre, hind, ENNReal.toReal_prod]
  refine Finset.prod_pos fun k _ ↦ ?_
  by_cases hk : k = k₀
  · have hcomp : (fun η ↦ statZ1 ξ₀ γ aGa r η k) ⁻¹' T k =
        {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)} := by
      ext η; simp [T, hk, statZ1_def]
    rw [hcomp, ← measureReal_def,
      prob_phaseOne_ge_eq_statPhaseOneProb k hξ₀.le (hγ k).le (ha k).le r,
      statPhaseOneProb_def, ite_eq_right (not_le.mpr hr)]
    split_ifs with hs
    · exfalso; exact absurd (mul_pos (mul_pos hξ₀ (hγ k)) (ha k)) (not_lt.mpr hs)
    · exact Real.exp_pos _
  · have hcomp : (fun η ↦ statZ1 ξ₀ γ aGa r η k) ⁻¹' T k =
        {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)}ᶜ := by
      ext η; simp [T, hk, statZ1_def]
    have hS_meas : MeasurableSet
        {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)} := by
      refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
    rw [hcomp, ← measureReal_def, measureReal_compl hS_meas,
      show (stdComplexGaussianMeasure (Fin K)).real univ = 1 by simp [measureReal_def],
      prob_phaseOne_ge_eq_statPhaseOneProb k hξ₀.le (hγ k).le (ha k).le r,
      statPhaseOneProb_def, ite_eq_right (not_le.mpr hr)]
    split_ifs with hs
    · simp
    · push Not at hs
      have hlt : Real.exp (-((2 ^ r - 1) / (ξ₀ * γ k * aGa k))) < 1 := by
        rw [Real.exp_lt_one_iff, neg_lt_zero]
        exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)) hs
      linarith

private lemma strict_integral_lt_of_le_of_pos_gap {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {f g : ι → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : ∀ x, f x ≤ g x) {S : Set ι} (hS : MeasurableSet S)
    (hS_pos : 0 < μ.real S) {c : ℝ} (hc : 0 < c) (hgap : ∀ x ∈ S, f x + c ≤ g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  let h : ι → ℝ := fun x ↦ f x + S.indicator (fun _ ↦ c) x
  have hh_int : Integrable h μ := hf.add ((integrable_const c).indicator hS)
  have hle : ∀ x, h x ≤ g x := fun x ↦ by
    dsimp [h]; by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hgap x hx
    · rw [Set.indicator_of_notMem hx, add_zero]; exact hfg x
  have hlt : ∫ x, f x ∂μ < ∫ x, h x ∂μ := by
    rw [integral_add hf ((integrable_const c).indicator hS), integral_indicator hS,
      setIntegral_const, smul_eq_mul]
    linarith [mul_pos hS_pos hc]
  exact hlt.trans_le (integral_mono hh_int hg hle)

private lemma two_user_cov_setup :
    ∃ (Γ : Matrix.HermFrobenius (Fin 2)) (θ : Fin 2 → ℝ),
      IsTransmitCov Γ ∧ ∀ k : Fin 2, quadForm Γ (ulaArrayVector 2 (θ k)) = 1 := by
  let I₂ : Matrix.HermFrobenius (Fin 2) :=
    Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  let Γ : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • I₂
  have hΓ_cov : IsTransmitCov Γ := by
    rw [isTransmitCov_iff]
    refine ⟨?_, ?_⟩
    · change (((1 / 2 : ℝ) • I₂).toMatrix).PosSemidef
      rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [hermTrace_smul, hermTrace_def, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
        Matrix.trace_one, Fintype.card_fin]
      norm_num
  have hq (t : ℝ) : quadForm Γ (ulaArrayVector 2 t) = 1 := by
    rw [quadForm_smul_left, quadForm_eq_re_dotProduct,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_mulVec]
    have hdot : (star (ulaArrayVector 2 t).ofLp ⬝ᵥ (ulaArrayVector 2 t).ofLp).re =
        ‖ulaArrayVector 2 t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hdot, norm_sq_ulaArrayVector]; norm_num
  exact ⟨Γ, ![0, Real.pi / 2], hΓ_cov, fun k ↦ hq _⟩

/-- Genuine-carrier counterexample showing that the unedited joint success probability expression
strictly overstates `statJointSuccessProb` due to missing Phase-1 relay gating and un-rooted
D2D power coefficients. -/
theorem exists_counterexample_uneditedJointSuccessProb :
    ∃ (Γ : Matrix.HermFrobenius (Fin 2)) (θ γ : Fin 2 → ℝ) (γd2d : Fin 2 → Fin 2 → ℝ)
      (ξ₁ ξ₂ : Fin 2 → ℝ),
      IsTransmitCov Γ ∧ (∀ k, 0 < γ k) ∧ (∀ j k, 0 < γd2d j k) ∧
      (∀ j, 0 < ξ₁ j) ∧ (∀ j, 0 < ξ₂ j) ∧
      let aGa := fun k ↦ quadForm Γ (ulaArrayVector 2 (θ k))
      statJointSuccessProb 1 γ aGa γd2d ξ₁ 1 <
        uneditedJointSuccessProb 1 γ aGa γd2d ξ₁ 1 ∧
      statJointSuccessProb 1 γ aGa γd2d ξ₁ 1 <
        uneditedJointSuccessProbNoGate 1 γ aGa γd2d ξ₁ 1 ∧
      statJointSuccessProb 1 γ aGa γd2d ξ₂ 1 <
        uneditedJointSuccessProbNoSqrt 1 γ aGa γd2d ξ₂ 1 := by
  obtain ⟨Γ, θ, hΓ_cov, haGa⟩ := two_user_cov_setup
  let γ : Fin 2 → ℝ := fun _ ↦ 1
  let γd2d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let ξ₁ : Fin 2 → ℝ := fun _ ↦ 1
  let ξ₂ : Fin 2 → ℝ := fun _ ↦ 4
  let aGa : Fin 2 → ℝ := fun k ↦ quadForm Γ (ulaArrayVector 2 (θ k))
  have haGa_pos : ∀ k, 0 < aGa k := fun k ↦ by dsimp [aGa]; rw [haGa k]; exact zero_lt_one
  refine ⟨Γ, θ, γ, γd2d, ξ₁, ξ₂, hΓ_cov, fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, ?_⟩
  dsimp only
  let μ := stdComplexGaussianMeasure (Fin 2)
  have hcond_int (ξ : Fin 2 → ℝ) (hξ : ∀ j, 0 ≤ ξ j) :
      Integrable (condJointSuccessProb 1 γ aGa γd2d ξ 1) μ :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_condJointSuccessProb 1 γ aGa γd2d ξ 1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        have h := condJointSuccessProb_mem_Icc (ξ₀ := 1) (γ := γ) (aGa := aGa)
          (fun _ _ ↦ zero_le_one) hξ 1 η
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  let g₁ (η_dir : Fin 2 → ℂ) (k : Fin 2) : ℝ :=
    if k ∈ statRelaySet 1 γ aGa 1 η_dir then 1 else Real.exp (-1)
  have hg₁_meas (k : Fin 2) : Measurable (fun η ↦ g₁ η k) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    simp only [mem_statRelaySet_iff]
    refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
  have hg₁_mem (η : Fin 2 → ℂ) (k : Fin 2) : g₁ η k ∈ Icc 0 1 := by
    dsimp [g₁]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
  have hg₁_int : Integrable (fun η ↦ ∏ k : Fin 2, g₁ η k) μ :=
    integrable_cond_prod_le_one g₁ hg₁_meas hg₁_mem
  have hnogate_eq : uneditedJointSuccessProbNoGate 1 γ aGa γd2d ξ₁ 1 =
      ∫ η_dir, ∏ k : Fin 2, g₁ η_dir k ∂μ := by
    rw [uneditedJointSuccessProbNoGate]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η_dir ↦
      Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [cond_factor_prob_eq 1 γ aGa (fun _ _ ↦ zero_le_one) (fun j ↦ Real.sqrt (ξ₁ j))
      zero_lt_one η_dir k]
    have hsum1 : ∑ j ∈ Finset.univ.erase k, γd2d j k * (Real.sqrt (ξ₁ j)) ^ 2 = 1 := by
      have hk_card : (Finset.univ.erase k).card = 1 := by simp [Finset.card_erase_of_mem]
      simp [γd2d, ξ₁, Finset.sum_const, hk_card]
    rw [hsum1, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    dsimp [g₁]; norm_num
  have huned_eq : uneditedJointSuccessProb 1 γ aGa γd2d ξ₁ 1 =
      ∫ η_dir, ∏ k : Fin 2, g₁ η_dir k ∂μ := by
    rw [uneditedJointSuccessProb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η_dir ↦
      Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [cond_factor_prob_swap_eq 1 γ aGa (fun _ _ ↦ zero_le_one) ξ₁ zero_lt_one η_dir k]
    have hsum1 : ∑ j ∈ Finset.univ.erase k, γd2d k j * ξ₁ j ^ 2 = 1 := by
      have hk_card : (Finset.univ.erase k).card = 1 := by simp [Finset.card_erase_of_mem]
      simp [γd2d, ξ₁, Finset.sum_const, hk_card]
    rw [hsum1, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    dsimp [g₁]; norm_num
  have hcond_le_g₁ (η : Fin 2 → ℂ) :
      condJointSuccessProb 1 γ aGa γd2d ξ₁ 1 η ≤ ∏ k : Fin 2, g₁ η k := by
    rw [condJointSuccessProb_def, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
    dsimp only; split_ifs with hbad
    · exact Finset.prod_nonneg fun k _ ↦ (hg₁_mem η k).1
    · push Not at hbad
      have hterm (k : Fin 2) :
          (if k ∈ statRelaySet 1 γ aGa 1 η then (1 : ℝ)
            else Real.exp (-(((2 : ℝ) ^ (1 : ℝ) - 1) /
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₁ j))) =
            g₁ η k := by
        dsimp [g₁]; by_cases hk : k ∈ statRelaySet 1 γ aGa 1 η
        · rw [ite_eq_left hk, ite_eq_left hk]
        · rw [ite_eq_right hk, ite_eq_right hk]
          have hpos := hbad k hk
          have hunemp : ((statRelaySet 1 γ aGa 1 η).erase k).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [hemp] at hpos
          have hcard1 : ((statRelaySet 1 γ aGa 1 η).erase k).card = 1 := by
            have hle : ((statRelaySet 1 γ aGa 1 η).erase k).card ≤
                (Finset.univ.erase k).card := Finset.card_le_card (Finset.erase_subset_erase _
                  (Finset.subset_univ _))
            have h1 : (Finset.univ.erase k).card = 1 := by simp [Finset.card_erase_of_mem]
            have hpos_c : 0 < ((statRelaySet 1 γ aGa 1 η).erase k).card :=
              Finset.Nonempty.card_pos hunemp
            omega
          have hsum1 : ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₁ j = 1 := by
            simp [γd2d, ξ₁, Finset.sum_const, hcard1]
          rw [hsum1]; norm_num
      have hprod : (∏ k : Fin 2, g₁ η k) =
          Real.exp (-∑ k ∈ Finset.univ \ statRelaySet 1 γ aGa 1 η,
            ((2 : ℝ) ^ (1 : ℝ) - 1) / ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k,
              γd2d j k * ξ₁ j) := by
        rw [Finset.prod_congr rfl fun k _ ↦ (hterm k).symm,
          ← Finset.prod_sdiff (Finset.subset_univ (statRelaySet 1 γ aGa 1 η))]
        have h1 : (∏ k ∈ statRelaySet 1 γ aGa 1 η,
            if k ∈ statRelaySet 1 γ aGa 1 η then (1 : ℝ)
            else Real.exp (-(((2 : ℝ) ^ (1 : ℝ) - 1) /
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₁ j))) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by rw [ite_eq_left hk]
        have h2 : (∏ k ∈ Finset.univ \ statRelaySet 1 γ aGa 1 η,
            if k ∈ statRelaySet 1 γ aGa 1 η then (1 : ℝ)
            else Real.exp (-(((2 : ℝ) ^ (1 : ℝ) - 1) /
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₁ j))) =
            ∏ k ∈ Finset.univ \ statRelaySet 1 γ aGa 1 η,
              Real.exp (-(((2 : ℝ) ^ (1 : ℝ) - 1) /
                ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₁ j)) :=
          Finset.prod_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_sdiff.mp hk).2
        rw [h2, h1, mul_one, ← Real.exp_sum, Finset.sum_neg_distrib]
      exact hprod.symm.le
  let E_empty : Set (Fin 2 → ℂ) := {η | statRelaySet 1 γ aGa 1 η = ∅}
  have hE_empty_meas : MeasurableSet E_empty := by
    rw [show E_empty = ⋂ k : Fin 2,
        {η : Fin 2 → ℂ | (1 : ℝ) ≤ Real.logb 2 (1 + 1 * γ k * ‖η k‖ ^ 2 * aGa k)}ᶜ by
      ext η; simp [E_empty, Finset.eq_empty_iff_forall_notMem, mem_statRelaySet_iff]]
    refine MeasurableSet.iInter fun k ↦ (measurableSet_le measurable_const ?_).compl
    simp only [Real.logb]; fun_prop
  have hE_empty_pos : 0 < μ.real E_empty :=
    statRelaySet_empty_prob_pos zero_le_one zero_lt_one (fun _ ↦ zero_lt_one) haGa_pos
  have hgap_empty : ∀ η ∈ E_empty,
      condJointSuccessProb 1 γ aGa γd2d ξ₁ 1 η + Real.exp (-2) ≤ ∏ k : Fin 2, g₁ η k := by
    intro η hη
    have hU : statRelaySet 1 γ aGa 1 η = ∅ := hη
    have hc0 : condJointSuccessProb 1 γ aGa γd2d ξ₁ 1 η = 0 := by
      rw [condJointSuccessProb_def, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
      dsimp only; rw [ite_eq_left ⟨0, by simp [hU]⟩]
    have hgprod : ∏ k : Fin 2, g₁ η k = Real.exp (-2) := by
      have h0 : (0 : Fin 2) ∉ statRelaySet 1 γ aGa 1 η := by simp [hU]
      have h1 : (1 : Fin 2) ∉ statRelaySet 1 γ aGa 1 η := by simp [hU]
      rw [Fin.prod_univ_two]
      dsimp only [g₁]
      rw [ite_eq_right h0, ite_eq_right h1, ← Real.exp_add]
      norm_num
    rw [hc0, hgprod, zero_add]
  have hlt_g₁ : statJointSuccessProb 1 γ aGa γd2d ξ₁ 1 < ∫ η_dir, ∏ k : Fin 2, g₁ η_dir k ∂μ := by
    rw [statJointSuccessProb_eq_integral_condJointSuccessProb zero_le_one (fun _ ↦ zero_le_one)
      (fun k ↦ (haGa_pos k).le) (fun _ _ ↦ zero_le_one) (fun _ ↦ zero_le_one) 1]
    exact strict_integral_lt_of_le_of_pos_gap μ (hcond_int ξ₁ (fun _ ↦ zero_le_one))
      hg₁_int hcond_le_g₁ hE_empty_meas hE_empty_pos (Real.exp_pos (-2)) hgap_empty
  refine ⟨?_, ?_, ?_⟩
  · rw [huned_eq]; exact hlt_g₁
  · rw [hnogate_eq]; exact hlt_g₁
  · let ξ₂_sq : Fin 2 → ℝ := fun j ↦ ξ₂ j ^ 2
    have hnosqrt_eq : uneditedJointSuccessProbNoSqrt 1 γ aGa γd2d ξ₂ 1 =
        ∫ η_dir, condJointSuccessProb 1 γ aGa γd2d ξ₂_sq 1 η_dir ∂μ := by
      rw [uneditedJointSuccessProbNoSqrt]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η_dir ↦ ?_)
      have hfac (k : Fin 2) :
          (stdComplexGaussianMeasure (Fin 2 × Fin 2)).real
              {η_d2d : Fin 2 × Fin 2 → ℂ |
                1 * (1 - statZ1 1 γ aGa 1 η_dir k) ≤
                  Real.logb 2 (1 + ‖∑ j ∈ Finset.univ.erase k,
                    (statZ1 1 γ aGa 1 η_dir j : ℂ) * (ξ₂ j : ℂ) *
                      d2dChannel (η_d2d (j, k)) (γd2d j k)‖ ^ 2)} =
            if k ∈ statRelaySet 1 γ aGa 1 η_dir then 1
            else if ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j ≤ 0 then 0
            else Real.exp (-((2 ^ (1 : ℝ) - 1) /
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j)) := by
        have hcast (η_d2d : Fin 2 × Fin 2 → ℂ) :
            (∑ j ∈ Finset.univ.erase k, (statZ1 1 γ aGa 1 η_dir j : ℂ) * (ξ₂ j : ℂ) *
                d2dChannel (η_d2d (j, k)) (γd2d j k)) =
              ∑ j ∈ Finset.univ.erase k,
                ((statZ1 1 γ aGa 1 η_dir j * ξ₂ j : ℝ) : ℂ) *
                  d2dChannel (η_d2d (j, k)) (γd2d j k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Complex.ofReal_mul]
        simp_rw [hcast]
        rw [cond_factor_prob_eq 1 γ aGa (fun _ _ ↦ zero_le_one)
          (fun j ↦ statZ1 1 γ aGa 1 η_dir j * ξ₂ j) zero_lt_one η_dir k]
        have hsum_eq :
            (∑ j ∈ Finset.univ.erase k, γd2d j k * (statZ1 1 γ aGa 1 η_dir j * ξ₂ j) ^ 2) =
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j := by
          rw [show (statRelaySet 1 γ aGa 1 η_dir).erase k =
              (Finset.univ.erase k).filter (· ∈ statRelaySet 1 γ aGa 1 η_dir) by
            ext j; simp [Finset.mem_erase, and_comm], Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [statZ1_eq_ite_mem_statRelaySet]; split_ifs <;> simp [ξ₂_sq]
        rw [hsum_eq]
      simp_rw [hfac]
      rw [condJointSuccessProb_def, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
      dsimp only; split_ifs with hbad
      · rcases hbad with ⟨k, hkU, hkD⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by
          rw [ite_eq_right hkU, ite_eq_left hkD])
      · push Not at hbad
        rw [← Finset.prod_sdiff (Finset.subset_univ (statRelaySet 1 γ aGa 1 η_dir))]
        have h1 : (∏ k ∈ statRelaySet 1 γ aGa 1 η_dir,
            if k ∈ statRelaySet 1 γ aGa 1 η_dir then (1 : ℝ)
            else if ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j ≤ 0 then 0
            else Real.exp (-((2 ^ (1 : ℝ) - 1) /
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j))) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by rw [ite_eq_left hk]
        have h2 : (∏ k ∈ Finset.univ \ statRelaySet 1 γ aGa 1 η_dir,
            if k ∈ statRelaySet 1 γ aGa 1 η_dir then (1 : ℝ)
            else if ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j ≤ 0 then 0
            else Real.exp (-((2 ^ (1 : ℝ) - 1) /
              ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j))) =
            ∏ k ∈ Finset.univ \ statRelaySet 1 γ aGa 1 η_dir,
              Real.exp (-((2 ^ (1 : ℝ) - 1) /
                ∑ j ∈ (statRelaySet 1 γ aGa 1 η_dir).erase k, γd2d j k * ξ₂_sq j)) :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hkU : k ∉ statRelaySet 1 γ aGa 1 η_dir := (Finset.mem_sdiff.mp hk).2
            rw [ite_eq_right hkU, ite_eq_right (not_le.mpr (hbad k hkU))]
        rw [h2, h1, mul_one, ← Real.exp_sum, Finset.sum_neg_distrib]
    have hcond_le_sq (η : Fin 2 → ℂ) :
        condJointSuccessProb 1 γ aGa γd2d ξ₂ 1 η ≤ condJointSuccessProb 1 γ aGa γd2d ξ₂_sq 1 η := by
      simp only [condJointSuccessProb_def, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte]
      have hD_le (k : Fin 2) :
          ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₂ j ≤
            ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₂_sq j :=
        Finset.sum_le_sum fun j _ ↦ by norm_num [γd2d, ξ₂, ξ₂_sq]
      by_cases h1 : ∃ k : Fin 2, k ∉ statRelaySet 1 γ aGa 1 η ∧
          ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₂ j ≤ 0
      · rw [ite_eq_left h1]
        split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le
      · rw [ite_eq_right h1]
        by_cases h2 : ∃ k : Fin 2, k ∉ statRelaySet 1 γ aGa 1 η ∧
            ∑ j ∈ (statRelaySet 1 γ aGa 1 η).erase k, γd2d j k * ξ₂_sq j ≤ 0
        · exfalso; rcases h2 with ⟨k, hkU, hkD⟩
          exact h1 ⟨k, hkU, (hD_le k).trans hkD⟩
        · rw [ite_eq_right h2, Real.exp_le_exp, neg_le_neg_iff]
          push Not at h1 h2
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkU : k ∉ statRelaySet 1 γ aGa 1 η := (Finset.mem_sdiff.mp hk).2
          exact div_le_div_of_nonneg_left (by norm_num) (h1 k hkU) (hD_le k)
    let E_sing : Set (Fin 2 → ℂ) := {η | statRelaySet 1 γ aGa 1 η = {0}}
    have hE_sing_meas : MeasurableSet E_sing := by
      rw [show E_sing =
          {η : Fin 2 → ℂ | (1 : ℝ) ≤ Real.logb 2 (1 + 1 * γ 0 * ‖η 0‖ ^ 2 * aGa 0)} ∩
          {η : Fin 2 → ℂ | ¬ (1 : ℝ) ≤ Real.logb 2 (1 + 1 * γ 1 * ‖η 1‖ ^ 2 * aGa 1)} by
        ext η; simp only [E_sing, Finset.ext_iff, Finset.mem_singleton, mem_statRelaySet_iff,
          mem_ofPred_eq, mem_inter_iff]
        constructor
        · intro h; refine ⟨(h 0).mpr rfl, fun h1 ↦ Fin.zero_ne_one ((h 1).mp h1).symm⟩
        · rintro ⟨h0, h1⟩ k; fin_cases k
          · simpa using h0
          · simpa using h1]
      have hm (k : Fin 2) : MeasurableSet
          {η : Fin 2 → ℂ | (1 : ℝ) ≤ Real.logb 2 (1 + 1 * γ k * ‖η k‖ ^ 2 * aGa k)} := by
        refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
      exact (hm 0).inter (hm 1).compl
    have hE_sing_pos : 0 < μ.real E_sing :=
      statRelaySet_singleton_zero_prob_pos (by decide) zero_lt_one zero_lt_one
        (fun _ ↦ zero_lt_one) haGa_pos
    let c_gap : ℝ := Real.exp (-1 / 16) - Real.exp (-1 / 4)
    have hc_gap_pos : 0 < c_gap := by
      dsimp [c_gap]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 / 4 : ℝ) < -1 / 16)]
    have hgap_sing : ∀ η ∈ E_sing,
        condJointSuccessProb 1 γ aGa γd2d ξ₂ 1 η + c_gap ≤
          condJointSuccessProb 1 γ aGa γd2d ξ₂_sq 1 η := by
      intro η hη
      have hU : statRelaySet 1 γ aGa 1 η = {0} := hη
      have hs4 :
          condJointSuccessProb 1 γ aGa γd2d ξ₂ 1 η = Real.exp (-1 / 4) := by
        rw [condJointSuccessProb_def, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
        dsimp only
        have hnot : ¬ ∃ k : Fin 2, k ∉ ({0} : Finset (Fin 2)) ∧
            ∑ j ∈ ({0} : Finset (Fin 2)).erase k, γd2d j k * ξ₂ j ≤ 0 := by
          rintro ⟨k, hkU, hkD⟩; fin_cases k
          · exact hkU (Finset.mem_singleton_self 0)
          · simp [γd2d, ξ₂] at hkD; linarith
        rw [hU, ite_eq_right hnot]
        have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
        rw [hsdiff, Finset.sum_singleton]; simp [γd2d, ξ₂]; norm_num
      have hs16 :
          condJointSuccessProb 1 γ aGa γd2d ξ₂_sq 1 η = Real.exp (-1 / 16) := by
        rw [condJointSuccessProb_def, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0)]
        dsimp only
        have hnot : ¬ ∃ k : Fin 2, k ∉ ({0} : Finset (Fin 2)) ∧
            ∑ j ∈ ({0} : Finset (Fin 2)).erase k, γd2d j k * ξ₂_sq j ≤ 0 := by
          rintro ⟨k, hkU, hkD⟩; fin_cases k
          · exact hkU (Finset.mem_singleton_self 0)
          · simp [γd2d, ξ₂_sq, ξ₂] at hkD
        rw [hU, ite_eq_right hnot]
        have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
        rw [hsdiff, Finset.sum_singleton]; simp [γd2d, ξ₂_sq, ξ₂]; ring_nf
      rw [hs4, hs16]; dsimp [c_gap]; linarith
    rw [statJointSuccessProb_eq_integral_condJointSuccessProb zero_le_one (fun _ ↦ zero_le_one)
        (fun k ↦ (haGa_pos k).le) (fun _ _ ↦ zero_le_one) (fun _ ↦ by norm_num [ξ₂]) 1,
      hnosqrt_eq]
    have hexact := strict_integral_lt_of_le_of_pos_gap μ (hcond_int ξ₂ (fun _ ↦ by norm_num [ξ₂]))
      (hcond_int ξ₂_sq (fun _ ↦ by norm_num [ξ₂_sq, ξ₂])) hcond_le_sq
      hE_sing_meas hE_sing_pos hc_gap_pos hgap_sing
    simpa [aGa] using hexact

end Erratum1

/-! ### 2. Discrepancies in the Single-Phase Baseline Selection (`\label{lem:baseline}`) -/

section Erratum2

private lemma integral_bool_half_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    (∫ ω, f ω ∂((1 / 2 : ENNReal) • Measure.count)) = (1 / 2 : ℝ) • (f false + f true) := by
  rw [integral_smul_measure, integral_count, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, Fintype.sum_bool, add_comm]

private lemma isProbabilityMeasure_bool_half_count :
    IsProbabilityMeasure ((1 / 2 : ENNReal) • (Measure.count : Measure Bool)) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    Fintype.card_bool]
  simp only [Nat.cast_ofNat, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma diag_nonneg_and_sum_le_one_err {Γ : Matrix.HermFrobenius (Fin 2)}
    (hΓ : IsTransmitCov Γ) :
    0 ≤ (Γ.toMatrix 0 0).re ∧ 0 ≤ (Γ.toMatrix 1 1).re ∧
      (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re ≤ 1 := by
  rcases (isTransmitCov_iff Γ).mp hΓ with ⟨hpsd, htr⟩
  have hsum : (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re = hermTrace Γ := by
    rw [hermTrace_def, Matrix.trace, Fin.sum_univ_two]; simp
  exact ⟨(RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1,
    (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1, hsum ▸ htr⟩

private lemma quadForm_smul_right {M : ℕ} (Γ : Matrix.HermFrobenius (Fin M)) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin M)) :
    quadForm Γ (c • v) = ‖c‖ ^ 2 * quadForm Γ v := by
  rw [quadForm_eq_re_dotProduct, quadForm_eq_re_dotProduct]
  have hstar : star (c • v.ofLp) = star c • star v.ofLp := by
    ext i; simp
  have hdot : star (c • v).ofLp ⬝ᵥ Γ.toMatrix.mulVec (c • v).ofLp =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp) := by
    rw [WithLp.ofLp_smul, hstar, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc c * (star c * (star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp))
        = (star c * c) * (star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp) := by ring
      _ = _ := by rw [hc]
  rw [hdot, Complex.re_ofReal_mul]

private lemma quadForm_e0 (Γ : Matrix.HermFrobenius (Fin 2)) :
    quadForm Γ (WithLp.toLp 2 ![1, 0]) = (Γ.toMatrix 0 0).re := by
  rw [quadForm_eq_re_dotProduct]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma quadForm_e1 (Γ : Matrix.HermFrobenius (Fin 2)) :
    quadForm Γ (WithLp.toLp 2 ![0, 1]) = (Γ.toMatrix 1 1).re := by
  rw [quadForm_eq_re_dotProduct]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma toMatrix_outerSelf_smul {M : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    (Matrix.HermFrobenius.outerSelf (c • v)).toMatrix =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • (Matrix.HermFrobenius.outerSelf v).toMatrix := by
  ext a b
  simp only [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Pi.star_apply,
    Complex.star_def, map_mul]
  have hc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc c * v.ofLp a * (starRingEnd ℂ c * starRingEnd ℂ (v.ofLp b))
      = (c * starRingEnd ℂ c) * (v.ofLp a * starRingEnd ℂ (v.ofLp b)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v.ofLp a * starRingEnd ℂ (v.ofLp b)) := by rw [hc]

private lemma outerSelf_e0_apply (i j : Fin 2) :
    (Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 ![(1 : ℂ), 0])).toMatrix i j =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]

private lemma outerSelf_e1_apply (i j : Fin 2) :
    (Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 ![0, (1 : ℂ)])).toMatrix i j =
      if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]

/-- The rank-one ULA fading channel `directChannel` does not satisfy the isotropic covariance
relation $\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] = \gamma_k \mathbf{I}_M$ whenever
`M ≥ 2`. -/
theorem exists_counterexample_ulaChannel_cov_mismatch :
    (∫ η : Unit → ℂ,
      (Matrix.HermFrobenius.outerSelf (directChannel (M := 2) (η ()) 1 (Real.pi / 2))).toMatrix 0 1
      ∂stdComplexGaussianMeasure Unit) ≠ ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 := by
  have hfn : (fun η : Unit → ℂ ↦
      (Matrix.HermFrobenius.outerSelf
        (directChannel (M := 2) (η ()) 1 (Real.pi / 2))).toMatrix 0 1) =
      fun η ↦ η () * star (η ()) := by
    ext η
    have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    simp [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, directChannel_def,
      ulaArrayVector_apply, hcos]
  have hmom : (∫ η : Unit → ℂ, η () * star (η ()) ∂stdComplexGaussianMeasure Unit) =
      (1 : Matrix Unit Unit ℂ) () () := by
    rw [stdComplexGaussianMeasure_def]
    simpa only [Pi.zero_apply, sub_zero] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.PosSemidef.one : (1 : Matrix Unit Unit ℂ).PosSemidef) () ()
  rw [hfn, hmom]
  simp

/-- Counterexample showing that Jensen's inequality in `\eqref{eq:lem1_proof1}` reverses
direction: for a channel law satisfying $\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] =
\mathbf{I}_2$, $\sup_{\mathbf{\Gamma}} \min_k \mathbb{E}[\mathbf{h}_k^{\mathrm{H}}
\mathbf{\Gamma} \mathbf{h}_k] = 1 < 2 \le \mathbb{E}[\max_{\mathbf{\Gamma}} \min_k
\mathbf{h}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{h}_k]$. -/
theorem exists_counterexample_lem1_jensen_reversal :
    ∃ (μ : Measure Bool) (H : Bool → Fin 2 → EuclideanSpace ℂ (Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ k i j,
        (∫ ω, (Matrix.HermFrobenius.outerSelf (H ω k)).toMatrix i j ∂μ) =
          ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) ∧
      let huniv : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
      sSup ((fun Γ : Matrix.HermFrobenius (Fin 2) ↦
          Finset.univ.inf' huniv fun k ↦ ∫ ω, quadForm Γ (H ω k) ∂μ) '' transmitCovSet 2) <
        ∫ ω, subsetMinQuadForm (H ω) Finset.univ huniv (mamCov (H ω) Finset.univ huniv) ∂μ := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.count
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bool_half_count
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let H : Bool → Fin 2 → EuclideanSpace ℂ (Fin 2) := fun ω _ ↦
    if ω then (Real.sqrt 2 : ℂ) • e₁ else (Real.sqrt 2 : ℂ) • e₀
  refine ⟨μ, H, hprob, ?_, ?_⟩
  · intro k i j
    rw [integral_bool_half_count]
    have h0 : (Matrix.HermFrobenius.outerSelf (H false k)).toMatrix i j =
        (2 : ℂ) * (Matrix.HermFrobenius.outerSelf e₀).toMatrix i j := by
      have hH : H false k = (Real.sqrt 2 : ℂ) • e₀ := rfl
      rw [hH, toMatrix_outerSelf_smul]
      simp [Matrix.smul_apply]
    have h1 : (Matrix.HermFrobenius.outerSelf (H true k)).toMatrix i j =
        (2 : ℂ) * (Matrix.HermFrobenius.outerSelf e₁).toMatrix i j := by
      have hH : H true k = (Real.sqrt 2 : ℂ) • e₁ := rfl
      rw [hH, toMatrix_outerSelf_smul]
      simp [Matrix.smul_apply]
    rw [h0, h1, Complex.real_smul]
    dsimp only [e₀, e₁]
    simp only [outerSelf_e0_apply, outerSelf_e1_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · dsimp only
    let huniv : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    have hq_exp (Γ : Matrix.HermFrobenius (Fin 2)) (k : Fin 2) :
        (∫ ω, quadForm Γ (H ω k) ∂μ) = hermTrace Γ := by
      rw [integral_bool_half_count]
      have h0 : quadForm Γ (H false k) = 2 * (Γ.toMatrix 0 0).re := by
        have hH : H false k = (Real.sqrt 2 : ℂ) • e₀ := rfl
        rw [hH, quadForm_smul_right, quadForm_e0]
        norm_num
      have h1 : quadForm Γ (H true k) = 2 * (Γ.toMatrix 1 1).re := by
        have hH : H true k = (Real.sqrt 2 : ℂ) • e₁ := rfl
        rw [hH, quadForm_smul_right, quadForm_e1]
        norm_num
      have htr : (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re = hermTrace Γ := by
        rw [hermTrace_def, Matrix.trace, Fin.sum_univ_two]; simp
      rw [h0, h1, smul_eq_mul]; linarith
    have hsup_le : sSup ((fun Γ : Matrix.HermFrobenius (Fin 2) ↦
        Finset.univ.inf' huniv fun k ↦ ∫ ω, quadForm Γ (H ω k) ∂μ) '' transmitCovSet 2) ≤ 1 := by
      refine csSup_le ⟨0, 0, (mem_transmitCovSet_iff _).mpr isTransmitCov_zero, by simp⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      have hle := Finset.inf'_le (fun k ↦ ∫ ω, quadForm Γ (H ω k) ∂μ) (Finset.mem_univ 0)
      rw [hq_exp Γ 0] at hle
      exact hle.trans ((isTransmitCov_iff _).mp ((mem_transmitCovSet_iff _).mp hΓ)).2
    have hm_ge (ω : Bool) :
        2 ≤ subsetMinQuadForm (H ω) Finset.univ huniv (mamCov (H ω) Finset.univ huniv) := by
      cases ω
      · have hcov : IsTransmitCov (Matrix.HermFrobenius.outerSelf e₀) :=
          isTransmitCov_outerSelf (by simp [e₀, EuclideanSpace.norm_sq_eq])
        have hmax := mamCov_isMaxOn (H false) Finset.univ huniv
          ((mem_transmitCovSet_iff _).mpr hcov)
        have hval : subsetMinQuadForm (H false) Finset.univ huniv
            (Matrix.HermFrobenius.outerSelf e₀) = 2 := by
          have hq (k : Fin 2) :
              quadForm (Matrix.HermFrobenius.outerSelf e₀) (H false k) = 2 := by
            have hH : H false k = (Real.sqrt 2 : ℂ) • e₀ := rfl
            rw [hH, quadForm_smul_right, quadForm_e0]
            simp [e₀, Matrix.HermFrobenius.toMatrix_outerSelf]
          rw [subsetMinQuadForm_def]; simp [hq]
        simpa [hval] using hmax
      · have hcov : IsTransmitCov (Matrix.HermFrobenius.outerSelf e₁) :=
          isTransmitCov_outerSelf (by simp [e₁, EuclideanSpace.norm_sq_eq])
        have hmax := mamCov_isMaxOn (H true) Finset.univ huniv
          ((mem_transmitCovSet_iff _).mpr hcov)
        have hval : subsetMinQuadForm (H true) Finset.univ huniv
            (Matrix.HermFrobenius.outerSelf e₁) = 2 := by
          have hq (k : Fin 2) :
              quadForm (Matrix.HermFrobenius.outerSelf e₁) (H true k) = 2 := by
            have hH : H true k = (Real.sqrt 2 : ℂ) • e₁ := rfl
            rw [hH, quadForm_smul_right, quadForm_e1]
            simp [e₁, Matrix.HermFrobenius.toMatrix_outerSelf]
          rw [subsetMinQuadForm_def]; simp [hq]
        simpa [hval] using hmax
    have hint_ge :
        2 ≤ ∫ ω, subsetMinQuadForm (H ω) Finset.univ huniv (mamCov (H ω) Finset.univ huniv) ∂μ := by
      rw [integral_bool_half_count, smul_eq_mul]
      linarith [hm_ge false, hm_ge true]
    linarith

/-- Counterexample showing that without channel-distribution symmetry (such as exchangeability),
selecting `topGainFinset γ m` is strictly suboptimal even when
$\mathbb{E}[\mathbf{h}_k \mathbf{h}_k^{\mathrm{H}}] = \gamma_k \mathbf{I}_M$ holds for every
user `k`. -/
theorem exists_counterexample_lem1_topGainFinset_suboptimal :
    ∃ (μ : Measure Bool) (γ : Fin 3 → ℝ) (H : Bool → Fin 3 → EuclideanSpace ℂ (Fin 2))
      (U : Finset (Fin 3)) (hU_card : U.card = 2),
      IsProbabilityMeasure μ ∧ (∀ k, 0 < γ k) ∧
      (∀ k i j,
        (∫ ω, (Matrix.HermFrobenius.outerSelf (H ω k)).toMatrix i j ∂μ) =
          ((γ k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) ∧
      let T := topGainFinset γ 2
      let hT : T.Nonempty := Finset.card_pos.mp ((card_topGainFinset γ (by decide)).trans_gt
        (by decide))
      let hU : U.Nonempty := Finset.card_pos.mp (hU_card ▸ by decide)
      (∫ ω, subsetMinQuadForm (H ω) T hT (mamCov (H ω) T hT) ∂μ) <
        ∫ ω, subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU) ∂μ := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.count
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bool_half_count
  let γ : Fin 3 → ℝ := ![32, 18, 25 / 2]
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let H : Bool → Fin 3 → EuclideanSpace ℂ (Fin 2) := fun ω ↦
    if ω then ![(8 : ℂ) • e₁, (6 : ℂ) • e₀, (5 : ℂ) • e₀]
    else ![(8 : ℂ) • e₀, (6 : ℂ) • e₁, (5 : ℂ) • e₁]
  let U : Finset (Fin 3) := {1, 2}
  have hU_card : U.card = 2 := by decide
  refine ⟨μ, γ, H, U, hU_card, hprob, fun k ↦ by fin_cases k <;> norm_num [γ], ?_, ?_⟩
  · intro k i j
    rw [integral_bool_half_count, Complex.real_smul]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [H, γ, e₀, e₁, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply] <;>
      norm_num
  · dsimp only
    let T := topGainFinset γ 2
    have hT_card : T.card = 2 := card_topGainFinset γ (by decide)
    have hT_eq : T = {0, 1} := by
      have h2_not : (2 : Fin 3) ∉ T := by
        intro h2
        have h01 : (0 : Fin 3) ∈ T ∧ (1 : Fin 3) ∈ T := by
          by_contra! hnot
          have hsub : T ⊆ if (0 : Fin 3) ∉ T then {1, 2} else {0, 2} := by
            intro x hx; fin_cases x <;> split_ifs with h0 <;> simp_all
          have hle : T.card ≤ 2 := (Finset.card_le_card hsub).trans (by split_ifs <;> decide)
          have hlt : ¬ (0 : Fin 3) ∈ T ∨ ¬ (1 : Fin 3) ∈ T := by tauto
          rcases hlt with h0 | h1
          · have hspec := topGainFinset_spec γ 2 h2 h0; norm_num [γ] at hspec
          · have hspec := topGainFinset_spec γ 2 h2 h1; norm_num [γ] at hspec
        have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ T := by
          intro x _; fin_cases x <;> [exact h01.1; exact h01.2; exact h2]
        have h3 := Finset.card_le_card hsub
        rw [show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide, hT_card] at h3
        omega
      have hsub : T ⊆ ({0, 1} : Finset (Fin 3)) := by
        intro x hx; fin_cases x <;> [simp; simp; exact absurd hx h2_not]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hT_card]; decide)
    have hT : T.Nonempty := Finset.card_pos.mp (hT_card ▸ by decide)
    have hU : U.Nonempty := Finset.card_pos.mp (hU_card ▸ by decide)
    have hT_le_ω (ω : Bool) :
        subsetMinQuadForm (H ω) T hT (mamCov (H ω) T hT) ≤ 576 / 25 := by
      have hcov := isTransmitCov_mamCov (H ω) T hT
      obtain ⟨ha0, hb0, htr⟩ := diag_nonneg_and_sum_le_one_err hcov
      have h0T : (0 : Fin 3) ∈ T := by rw [hT_eq]; simp
      have h1T : (1 : Fin 3) ∈ T := by rw [hT_eq]; simp
      have hm0 := (subsetMinQuadForm_def (H ω) T hT (mamCov (H ω) T hT)).symm ▸
        Finset.inf'_le (fun k ↦ quadForm (mamCov (H ω) T hT) (H ω k)) h0T
      have hm1 := (subsetMinQuadForm_def (H ω) T hT (mamCov (H ω) T hT)).symm ▸
        Finset.inf'_le (fun k ↦ quadForm (mamCov (H ω) T hT) (H ω k)) h1T
      cases ω
      · have hq0 : quadForm (mamCov (H false) T hT) (H false 0) =
            64 * ((mamCov (H false) T hT).toMatrix 0 0).re := by
          have hH : H false 0 = (8 : ℂ) • e₀ := rfl
          rw [hH, quadForm_smul_right, quadForm_e0]; norm_num
        have hq1 : quadForm (mamCov (H false) T hT) (H false 1) =
            36 * ((mamCov (H false) T hT).toMatrix 1 1).re := by
          have hH : H false 1 = (6 : ℂ) • e₁ := rfl
          rw [hH, quadForm_smul_right, quadForm_e1]; norm_num
        linarith
      · have hq0 : quadForm (mamCov (H true) T hT) (H true 0) =
            64 * ((mamCov (H true) T hT).toMatrix 1 1).re := by
          have hH : H true 0 = (8 : ℂ) • e₁ := rfl
          rw [hH, quadForm_smul_right, quadForm_e1]; norm_num
        have hq1 : quadForm (mamCov (H true) T hT) (H true 1) =
            36 * ((mamCov (H true) T hT).toMatrix 0 0).re := by
          have hH : H true 1 = (6 : ℂ) • e₀ := rfl
          rw [hH, quadForm_smul_right, quadForm_e0]; norm_num
        linarith
    have hU_ge_ω (ω : Bool) :
        25 ≤ subsetMinQuadForm (H ω) U hU (mamCov (H ω) U hU) := by
      cases ω
      · have hcov : IsTransmitCov (Matrix.HermFrobenius.outerSelf e₁) :=
          isTransmitCov_outerSelf (by simp [e₁, EuclideanSpace.norm_sq_eq])
        refine le_trans ?_ (mamCov_isMaxOn (H false) U hU ((mem_transmitCovSet_iff _).mpr hcov))
        rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
        intro k hk
        fin_cases k
        · simp [U] at hk
        · have hH : H false ⟨1, by decide⟩ = (6 : ℂ) • e₁ := rfl
          dsimp only; rw [hH, quadForm_smul_right, quadForm_e1]
          simp [e₁, Matrix.HermFrobenius.toMatrix_outerSelf]; norm_num
        · have hH : H false ⟨2, by decide⟩ = (5 : ℂ) • e₁ := rfl
          dsimp only; rw [hH, quadForm_smul_right, quadForm_e1]
          simp [e₁, Matrix.HermFrobenius.toMatrix_outerSelf]; norm_num
      · have hcov : IsTransmitCov (Matrix.HermFrobenius.outerSelf e₀) :=
          isTransmitCov_outerSelf (by simp [e₀, EuclideanSpace.norm_sq_eq])
        refine le_trans ?_ (mamCov_isMaxOn (H true) U hU ((mem_transmitCovSet_iff _).mpr hcov))
        rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
        intro k hk
        fin_cases k
        · simp [U] at hk
        · have hH : H true ⟨1, by decide⟩ = (6 : ℂ) • e₀ := rfl
          dsimp only; rw [hH, quadForm_smul_right, quadForm_e0]
          simp [e₀, Matrix.HermFrobenius.toMatrix_outerSelf]; norm_num
        · have hH : H true ⟨2, by decide⟩ = (5 : ℂ) • e₀ := rfl
          dsimp only; rw [hH, quadForm_smul_right, quadForm_e0]
          simp [e₀, Matrix.HermFrobenius.toMatrix_outerSelf]; norm_num
    rw [integral_bool_half_count, integral_bool_half_count, smul_eq_mul, smul_eq_mul]
    linarith [hT_le_ω false, hT_le_ω true, hU_ge_ω false, hU_ge_ω true]

end Erratum2

end Papers.arxiv_2102_01624
