module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.BiasAnalysis
public import Papers.arxiv_2109_11692.DecentralizedConvergence
public import Papers.arxiv_2109_11692.IndependentAgents
public import Papers.arxiv_2109_11692.OptimalPolicyLocality

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2109_11692.ValueDecay
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coupled 2-Agent Softmax MDP Model Construction & Properties

Constructs a genuinely coupled $2$-agent softmax MDP over the connected graph $K = \mathrm{Fin}\,2$
and verifies every model-level hypothesis used by the joint non-vacuity witness in
`Papers.arxiv_2109_11692.CoupledMDPWitness`: bounded rewards, `DobrushinDynamicsAssm`,
non-independence (`¬ IsIndependentAgents`), global $\delta$-smoothness (`TauCeti.HasLipschitzGrad`),
`LocalPolicyAssm`, Proposition 6 (`QExpDecayProp` and `VExpDecayProp`), Proposition 17
(`MinInfluenceAssm` and `optLocalQ` exponential decay), concentrability, localized loss bounds,
initial suboptimality gap, and strictly positive outside score gradient norm $\omega_r = 1/4 > 0$.

## Main declarations

- `Papers.arxiv_2109_11692.cwS`, `Papers.arxiv_2109_11692.cwA`,
  `Papers.arxiv_2109_11692.cwG`, `Papers.arxiv_2109_11692.cwP`,
  `Papers.arxiv_2109_11692.cwR`, `Papers.arxiv_2109_11692.cwπStar`,
  `Papers.arxiv_2109_11692.cwμ`, `Papers.arxiv_2109_11692.cwν`,
  `Papers.arxiv_2109_11692.cwActiveCoords`, `Papers.arxiv_2109_11692.cwπParam`,
  `Papers.arxiv_2109_11692.cwSRef`, `Papers.arxiv_2109_11692.cwTheta0`: explicit coupled
  $2$-agent softmax MDP data.
- `Papers.arxiv_2109_11692.cwP_dobrushin`, `Papers.arxiv_2109_11692.cwP_coupled`,
  `Papers.arxiv_2109_11692.cwπParam_smooth`, `Papers.arxiv_2109_11692.cw_localPolicyAssm`,
  `Papers.arxiv_2109_11692.cw_expDecay_of_zero`, `Papers.arxiv_2109_11692.cw_optLocalQ_bounds`,
  `Papers.arxiv_2109_11692.cw_cov_le_sixteen`,
  `Papers.arxiv_2109_11692.cw_init_suboptimality_gap`,
  `Papers.arxiv_2109_11692.cw_hω_out_theta0`: verified dynamics, locality, smoothness, and
  Proposition 20 tail gradient properties on the coupled witness.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Model assumptions and properties across Sections 2.1–2.2 (`ass:dobr`, `ass:pol`, `ass:pol2`,
  `prop:decay`), Section 4 (`thm:main`), Appendix C (`ass:mininfl`, `prop:optdecay`), and Appendix G
  (`prop:bias`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Coupled 2-Agent Softmax MDP Definitions & Verification Helpers -/

section CoupledWitnessConstruction

/-- Local state type `Fin 2` for each agent in the coupled $2$-agent witness MDP. -/
abbrev cwS : Fin 2 → Type := fun _ ↦ Fin 2

/-- Local action type `Fin 2` for each agent in the coupled $2$-agent witness MDP. -/
abbrev cwA : Fin 2 → Type := fun _ ↦ Fin 2

/-- Complete $2$-vertex interaction graph `⊤ : SimpleGraph (Fin 2)`. -/
def cwG : SimpleGraph (Fin 2) := ⊤

/-- The $2$-agent witness graph `cwG` is connected. -/
lemma cwG_connected : cwG.Connected := SimpleGraph.connected_top

private lemma cwG_dist_eq (i j : Fin 2) : cwG.dist i j = if i = j then 0 else 1 := by
  by_cases h : i = j
  · subst h; simp [cwG, SimpleGraph.dist_self]
  · simp only [h, ↓reduceIte]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr h

private lemma cw_ball_zero (k : Fin 2) : ball cwG k 0 = {k} := by
  ext j; simp [mem_ball_iff, cwG_dist_eq, eq_comm]

private lemma cw_other_ne (k : Fin 2) : 1 - k ≠ k := by fin_cases k <;> decide
private lemma cw_other_other (k : Fin 2) : 1 - (1 - k) = k := by fin_cases k <;> rfl
private lemma cw_fin2_eq_or_eq (j k : Fin 2) : j = k ∨ j = 1 - k := by
  fin_cases j <;> fin_cases k <;> decide

private def pStay : PMF (Fin 2) :=
  PMF.ofFintype (fun b : Fin 2 ↦
    if b = 1 then ENNReal.ofReal (9 / 16) else ENNReal.ofReal (7 / 16)) (by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 7 / 16) (by norm_num : (0 : ℝ) ≤ 9 / 16)]
    norm_num)

private def pFlip : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two]
    simp only [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num)

private lemma pStay_toReal (b : Fin 2) :
    (pStay b).toReal = if b = 1 then 9 / 16 else 7 / 16 := by
  fin_cases b <;> simp [pStay, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 16),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 16)]

private lemma pFlip_toReal (b : Fin 2) : (pFlip b).toReal = 1 / 2 := by
  simp [pFlip]

private lemma tv_pStay_pFlip :
    ProbabilityTheory.probTvDist pStay.toMeasure pFlip.toMeasure = 1 / 16 := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs, Fin.sum_univ_two]
  simp only [Fin.isValue, pmf_toMeasure_real_singleton, pStay_toReal, pFlip_toReal]
  norm_num

/-- Coupled transition kernels where agent `k`'s next state depends on neighbor `1 - k`'s state
and action. -/
def cwP : ∀ _ : Fin 2, GlobalState cwS → GlobalAction cwA → PMF (Fin 2) :=
  fun k s a ↦ if s (1 - k) = 1 ∧ a (1 - k) = 1 then pStay else pFlip

/-- Dobrushin coupling influence matrix `C_{i, j} = 1/16` for `j = 1 - i` and `0` otherwise. -/
def cwC : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j = 1 - i then 1 / 16 else 0

/-- Local rewards `(7 / 8) * 1_{a_k = 1} + (1 / 8) * 1_{s_k = 1}` bounded in `[0, 1]`. -/
def cwR : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ :=
  fun _ s_k a_k ↦ (if a_k = 1 then 7 / 8 else 0) + (if s_k = 1 then 1 / 8 else 0)

/-- Deterministic target policy selecting local action `1` at every state. -/
def cwπStar : ∀ _ : Fin 2, GlobalState cwS → PMF (Fin 2) := fun _ _ ↦ PMF.pure 1

/-- Uniform initial global state distribution. -/
def cwμ : PMF (GlobalState cwS) := ProbabilityTheory.uniformPMF (GlobalState cwS)

/-- Uniform global state-action visitation / restart distribution. -/
def cwν : PMF (GlobalState cwS × GlobalAction cwA) :=
  ProbabilityTheory.uniformPMF (GlobalState cwS × GlobalAction cwA)

/-- Singleton active parameter coordinate set `{k}` for agent `k` at localization radius `0`. -/
def cwActiveCoords : Fin 2 → Finset (Fin 2) := fun k ↦ {k}

/-- Reference global state `fun _ ↦ 0` used in truncated score gradients. -/
def cwSRef : GlobalState cwS := fun _ ↦ 0

/-- Initial zero parameter vector `fun _ ↦ 0`. -/
def cwTheta0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

private def cwU (k : Fin 2) (s : GlobalState cwS) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = k then (if s k = 1 then 1 else 1 / 2)
    else (1 / 4) * (if s (1 - k) = 1 then 1 else -1)

private def cwScore (k : Fin 2) (θ_k : EuclideanSpace ℝ (Fin 2)) (s : GlobalState cwS)
    (a_k : Fin 2) : ℝ :=
  (if a_k = 1 then (1 : ℝ) else -1) * inner ℝ (cwU k s) θ_k

/-- Softmax local policy class parameterized by `θ_k : EuclideanSpace ℝ (Fin 2)`. -/
def cwπParam (k : Fin 2) (θ_k : EuclideanSpace ℝ (Fin 2)) (s : GlobalState cwS) :
    PMF (Fin 2) :=
  softmaxLocalPolicy cwScore (fun _ ↦ θ_k) k s

/-- Local rewards of the coupled $2$-agent witness lie in `[0, 1]`. -/
lemma cwR_bounds (k s_k a_k : Fin 2) : 0 ≤ cwR k s_k a_k ∧ cwR k s_k a_k ≤ 1 := by
  fin_cases s_k <;> fin_cases a_k <;> norm_num [cwR]

/-- `cwP` satisfies `DobrushinDynamicsAssm` with `γ = 1/4`, `β = Real.log 2`, and `ρ = 1/8`. -/
lemma cwP_dobrushin :
    DobrushinDynamicsAssm cwG cwP (1 / 4) cwC (Real.log 2) (1 / 8) := by
  rw [dobrushinDynamicsAssm_def]
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  refine ⟨fun i j ↦ by dsimp [cwC]; split_ifs <;> norm_num, hlog2, by norm_num, by norm_num, ?_, ?_⟩
  · intro i j s a s'_j a'_j
    by_cases hji : j = 1 - i
    · have hle : ProbabilityTheory.probTvDist (cwP i s a).toMeasure
          (cwP i (ProbabilityTheory.updateCoord s j s'_j)
            (ProbabilityTheory.updateCoord a j a'_j)).toMeasure ≤ 1 / 16 := by
        dsimp only [cwP]; split_ifs
        · simp
        · exact tv_pStay_pFlip.le
        · rw [ProbabilityTheory.probTvDist_comm]; exact tv_pStay_pFlip.le
        · simp
      simpa [cwC, hji] using hle
    · have hne : 1 - i ≠ j := fun h ↦ hji h.symm
      simp [cwP, cwC, hji, ProbabilityTheory.updateCoord_of_ne hne]
  · intro k
    have hk_ne : k ≠ 1 - k := (cw_other_ne k).symm
    have hsum : ∑ j : Fin 2, Real.exp (Real.log 2 * (cwG.dist k j : ℝ)) * cwC k j =
        Real.exp (Real.log 2 * (cwG.dist k (1 - k) : ℝ)) * cwC k (1 - k) := by
      rw [Finset.sum_eq_single (1 - k)]
      · intro j _ hj
        rcases cw_fin2_eq_or_eq j k with rfl | rfl
        · simp [cwC, hk_ne]
        · exact absurd rfl hj
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, cwG_dist_eq k (1 - k), ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne), Nat.cast_one,
      mul_one, Real.exp_log (by norm_num)]
    simp [cwC]; norm_num

/-- `cwP` is genuinely coupled and cannot be represented via independent agent MDPs. -/
lemma cwP_coupled (π_0 : ∀ _ : Fin 2, GlobalState cwS → PMF (Fin 2)) :
    ¬ ∃ P_ind π_ind, IsIndependentAgents cwP P_ind π_0 π_ind := by
  rintro ⟨P_ind, π_ind, h⟩
  rw [isIndependentAgents_def] at h
  rcases h with ⟨hP, _⟩
  let s₀ : GlobalState cwS := fun _ ↦ 0
  let s₁ : GlobalState cwS := fun j ↦ if j = 1 then 1 else 0
  let a₁ : GlobalAction cwA := fun _ ↦ 1
  have heq : cwP 0 s₀ a₁ = cwP 0 s₁ a₁ := by
    rw [hP 0 s₀ a₁, hP 0 s₁ a₁]
    simp [s₀, s₁]
  have hp := congrArg (fun p : PMF (Fin 2) ↦ (p 1).toReal) heq
  simp [cwP, s₀, s₁, a₁, pFlip_toReal, pStay_toReal] at hp
  norm_num at hp

private lemma cwU_norm_sq_le (k : Fin 2) (s : GlobalState cwS) : ‖cwU k s‖ ^ 2 ≤ 17 / 16 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin 2, ‖(cwU k s).ofLp i‖ ^ 2 =
      if i = k then (if s k = 1 then (1 : ℝ) else 1 / 4) else 1 / 16 := fun i ↦ by
    by_cases hi : i = k
    · simp only [cwU, hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      split_ifs <;> norm_num
    · simp only [cwU, hi, ↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow]
      split_ifs <;> norm_num
  have hne : k ≠ 1 - k := (cw_other_ne k).symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have her : ∑ x ∈ Finset.univ.erase k, ‖(cwU k s).ofLp x‖ ^ 2 = 1 / 16 := by
    rw [Finset.sum_eq_single (1 - k)]
    · rw [hterm (1 - k), ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
    · intro j hj hne'; have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rcases cw_fin2_eq_or_eq j k with rfl | rfl
      · exact absurd rfl hjk
      · exact absurd rfl hne'
    · intro hn; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hn
  rw [hterm k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, her]
  split_ifs <;> norm_num

private lemma cwU_norm_le_five_fourths (k : Fin 2) (s : GlobalState cwS) :
    ‖cwU k s‖ ≤ 5 / 4 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  exact (cwU_norm_sq_le k s).trans (by norm_num)

private lemma cw_phi_lip (z₁ z₂ : ℝ) :
    let φ : ℝ → ℝ := fun z ↦ (Real.exp z - Real.exp (-z)) / (Real.exp (-z) + Real.exp z)
    |φ z₁ - φ z₂| ≤ |z₁ - z₂| := by
  intro φ
  let φ' : ℝ → ℝ := fun z ↦
    ((Real.exp z + Real.exp (-z)) * (Real.exp (-z) + Real.exp z) -
      (Real.exp z - Real.exp (-z)) * (-Real.exp (-z) + Real.exp z)) /
      (Real.exp (-z) + Real.exp z) ^ 2
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ), HasDerivWithinAt φ (φ' z) Set.univ z := fun z _ ↦ by
    have hnum : HasDerivAt (fun x ↦ Real.exp x - Real.exp (-x))
        (Real.exp z + Real.exp (-z)) z := by
      have h1 := (Real.hasDerivAt_exp z).fun_sub
        ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z))
      simpa [mul_neg_one, sub_neg_eq_add] using h1
    have hden : HasDerivAt (fun x ↦ Real.exp (-x) + Real.exp x)
        (-Real.exp (-z) + Real.exp z) z := by
      have h1 := ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).fun_add
        (Real.hasDerivAt_exp z)
      simpa [mul_neg_one] using h1
    have hne : Real.exp (-z) + Real.exp z ≠ 0 :=
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    exact (hnum.div hden hne).hasDerivWithinAt
  have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖φ' z‖ ≤ 1 := fun z _ ↦ by
    have hden_pos : 0 < (Real.exp (-z) + Real.exp z) ^ 2 :=
      pow_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) 2
    have hprod : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnum_eq : (Real.exp z + Real.exp (-z)) * (Real.exp (-z) + Real.exp z) -
        (Real.exp z - Real.exp (-z)) * (-Real.exp (-z) + Real.exp z) = 4 := by
      calc _ = 4 * (Real.exp z * Real.exp (-z)) := by ring
        _ = 4 := by rw [hprod]; ring
    have h4le : 4 ≤ (Real.exp (-z) + Real.exp z) ^ 2 := by
      have hsq : 0 ≤ (Real.exp (-z) - Real.exp z) ^ 2 := sq_nonneg _
      have hid : (Real.exp (-z) + Real.exp z) ^ 2 =
          (Real.exp (-z) - Real.exp z) ^ 2 + 4 * (Real.exp z * Real.exp (-z)) := by ring
      rw [hid, hprod]; linarith
    dsimp only [φ']
    rw [hnum_eq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) hden_pos.le)]
    exact div_le_one_of_le₀ h4le hden_pos.le
  simpa only [Real.norm_eq_abs, one_mul] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)

private lemma cwScore_hasGradientAt (k : Fin 2) (θ_k : EuclideanSpace ℝ (Fin 2))
    (s : GlobalState cwS) (b : Fin 2) :
    HasGradientAt (fun θ' ↦ cwScore k θ' s b)
      ((if b = 1 then (1 : ℝ) else -1) • cwU k s) θ_k := by
  have hfn : (fun θ' ↦ cwScore k θ' s b) = fun θ' ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((if b = 1 then (1 : ℝ) else -1) • cwU k s) θ' := by
    ext θ'
    simp only [cwScore, InnerProductSpace.toDual_apply_apply]
    split_ifs <;> simp [inner_neg_left]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) _).hasFDerivAt

private lemma cwπParam_grad_log_eq (k : Fin 2) (θ_k : EuclideanSpace ℝ (Fin 2))
    (s : GlobalState cwS) (a_k : Fin 2) :
    let φ : ℝ → ℝ := fun z ↦ (Real.exp z - Real.exp (-z)) / (Real.exp (-z) + Real.exp z)
    HasGradientAt (fun θ' ↦ Real.log ((cwπParam k θ' s a_k).toReal))
      (((if a_k = 1 then (1 : ℝ) else -1) - φ (inner ℝ (cwU k s) θ_k)) • cwU k s) θ_k ∧
      gradient (fun θ' ↦ Real.log ((cwπParam k θ' s a_k).toReal)) θ_k =
        ((if a_k = 1 then (1 : ℝ) else -1) - φ (inner ℝ (cwU k s) θ_k)) • cwU k s := by
  intro φ
  have hg := hasGradientAt_log_softmaxLocalPolicy cwScore
    (fun j _ s' b ↦ (if b = 1 then (1 : ℝ) else -1) • cwU j s') k θ_k s
    (fun b ↦ cwScore_hasGradientAt k θ_k s b) a_k
  have hp : ∀ b : Fin 2,
      (softmaxLocalPolicy cwScore (fun _ ↦ θ_k) k s b).toReal =
        Real.exp (cwScore k θ_k s b) /
          (Real.exp (-inner ℝ (cwU k s) θ_k) + Real.exp (inner ℝ (cwU k s) θ_k)) := fun b ↦ by
    rw [softmaxLocalPolicy_toReal_apply, Fin.sum_univ_two]
    simp [cwScore]
  have hvec : ((if a_k = 1 then (1 : ℝ) else -1) • cwU k s -
      ∑ a' : Fin 2, (softmaxLocalPolicy cwScore (fun _ ↦ θ_k) k s a').toReal •
        ((if a' = 1 then (1 : ℝ) else -1) • cwU k s)) =
      ((if a_k = 1 then (1 : ℝ) else -1) - φ (inner ℝ (cwU k s) θ_k)) • cwU k s := by
    rw [Fin.sum_univ_two, hp 0, hp 1]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, cwScore, one_mul, neg_one_mul]
    rw [smul_smul, smul_smul, ← add_smul, ← sub_smul]
    congr 1; dsimp only [φ]; ring
  rw [hvec] at hg
  exact ⟨hg, hg.gradient⟩

/-- Uniform norm bound `5 / 2` on the log-probability score gradient of `cwπParam`. -/
lemma cwπParam_grad_log_norm_le (k : Fin 2) (θ_k : EuclideanSpace ℝ (Fin 2))
    (s : GlobalState cwS) (a_k : Fin 2) :
    ‖gradient (fun θ' ↦ Real.log ((cwπParam k θ' s a_k).toReal)) θ_k‖ ≤ 5 / 2 := by
  rw [(cwπParam_grad_log_eq k θ_k s a_k).2, norm_smul, Real.norm_eq_abs]
  set z := inner ℝ (cwU k s) θ_k
  have hden : 0 < Real.exp (-z) + Real.exp z := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hphi : |(Real.exp z - Real.exp (-z)) / (Real.exp (-z) + Real.exp z)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> linarith [Real.exp_pos z, Real.exp_pos (-z)]
  have hc : |(if a_k = 1 then (1 : ℝ) else -1) -
      (Real.exp z - Real.exp (-z)) / (Real.exp (-z) + Real.exp z)| ≤ 2 :=
    (abs_sub _ _).trans (by
      have h1 : |(if a_k = 1 then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
      linarith)
  exact (mul_le_mul hc (cwU_norm_le_five_fourths k s) (norm_nonneg _) zero_le_two).trans
    (by norm_num)

/-- Global log-policy smoothness `TauCeti.HasLipschitzGrad ... 2` for `cwπParam`. -/
lemma cwπParam_smooth (s : GlobalState cwS) (a : GlobalAction cwA) :
    TauCeti.HasLipschitzGrad 2
      (fun θ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦
        Real.log ((globalPolicy (fun k ↦ cwπParam k (θ.ofLp k)) s a).toReal))
      (gradient fun θ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦
        Real.log ((globalPolicy (fun k ↦ cwπParam k (θ.ofLp k)) s a).toReal)) := by
  refine hasLipschitzGrad_log_globalPolicy_of_local cwπParam s a zero_le_two
    (fun j θ_j ↦ softmaxLocalPolicy_ne_zero _ _ j s (a j)) fun k ↦ ?_
  refine hasLipschitzGrad_of_differentiable_lipschitzGradient zero_le_two
    (fun θ_k ↦ (cwπParam_grad_log_eq k θ_k s (a k)).1.differentiableAt) ?_
  intro θ₁ θ₂
  rw [(cwπParam_grad_log_eq k θ₁ s (a k)).2, (cwπParam_grad_log_eq k θ₂ s (a k)).2, ← sub_smul]
  set z₁ := inner ℝ (cwU k s) θ₁
  set z₂ := inner ℝ (cwU k s) θ₂
  have hcoef : ((if a k = 1 then (1 : ℝ) else -1) -
        (Real.exp z₁ - Real.exp (-z₁)) / (Real.exp (-z₁) + Real.exp z₁)) -
      ((if a k = 1 then (1 : ℝ) else -1) -
        (Real.exp z₂ - Real.exp (-z₂)) / (Real.exp (-z₂) + Real.exp z₂)) =
      ((Real.exp z₂ - Real.exp (-z₂)) / (Real.exp (-z₂) + Real.exp z₂) -
        (Real.exp z₁ - Real.exp (-z₁)) / (Real.exp (-z₁) + Real.exp z₁)) := by ring
  rw [hcoef, norm_smul, Real.norm_eq_abs]
  calc
    |_ - _| * ‖cwU k s‖ ≤ |z₂ - z₁| * ‖cwU k s‖ :=
        mul_le_mul_of_nonneg_right (cw_phi_lip _ _) (norm_nonneg _)
    _ = |inner ℝ (cwU k s) (θ₂ - θ₁)| * ‖cwU k s‖ := by dsimp only [z₁, z₂]; rw [inner_sub_right]
    _ ≤ (‖cwU k s‖ * ‖θ₂ - θ₁‖) * ‖cwU k s‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖cwU k s‖ ^ 2 * ‖θ₁ - θ₂‖ := by rw [norm_sub_rev]; ring
    _ ≤ 2 * ‖θ₁ - θ₂‖ :=
        mul_le_mul_of_nonneg_right ((cwU_norm_sq_le k s).trans (by norm_num)) (norm_nonneg _)

private lemma cwU_inner_of_compl_zero {k : Fin 2} {θ_k : EuclideanSpace ℝ (Fin 2)}
    (hθ : restrictCoords (cwActiveCoords k)ᶜ θ_k = 0) (s : GlobalState cwS) :
    inner ℝ (cwU k s) θ_k = (if s k = 1 then (1 : ℝ) else 1 / 2) * θ_k.ofLp k := by
  have hzero : θ_k.ofLp (1 - k) = 0 := by
    have hmem : 1 - k ∈ (cwActiveCoords k)ᶜ := by simp [cwActiveCoords, cw_other_ne k]
    simpa [hmem] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp (1 - k)) hθ
  rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hne : k ≠ 1 - k := (cw_other_ne k).symm
  have her : ∑ x ∈ Finset.univ.erase k, inner ℝ ((cwU k s).ofLp x) (θ_k.ofLp x) = 0 := by
    rw [Finset.sum_eq_single (1 - k)]
    · simp [RCLike.inner_apply, hzero]
    · intro j hj hne'; have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rcases cw_fin2_eq_or_eq j k with rfl | rfl <;> contradiction
    · intro hn; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hn
  rw [her, add_zero, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  simp [cwU]

/-- `cwπParam` satisfies `LocalPolicyAssm` at radius `0` on parameters supported in
`cwActiveCoords`. -/
lemma cw_localPolicyAssm :
    LocalPolicyAssm cwG cwπParam
      (fun k θ_k s a_k ↦ restrictCoords (cwActiveCoords k)
        (gradient (fun θ' ↦ Real.log ((cwπParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (cwActiveCoords k)ᶜ θ_k = 0) 0 := by
  rw [localPolicyAssm_def]
  refine ⟨fun k θ hθ s s' hs ↦ ?_, fun k θ hθ s s' a_k hs ↦ ?_⟩
  · have hsk : s k = s' k := hs k (self_mem_ball cwG k 0)
    have hin : inner ℝ (cwU k s) (θ k) = inner ℝ (cwU k s') (θ k) := by
      rw [cwU_inner_of_compl_zero hθ s, cwU_inner_of_compl_zero hθ s', hsk]
    have hfun : cwScore k (θ k) s = cwScore k (θ k) s' := by ext b; simp [cwScore, hin]
    simp [cwπParam, softmaxLocalPolicy_def, hfun]
  · have hsk : s k = s' k := hs k (self_mem_ball cwG k 0)
    have hin : inner ℝ (cwU k s) (θ k) = inner ℝ (cwU k s') (θ k) := by
      rw [cwU_inner_of_compl_zero hθ s, cwU_inner_of_compl_zero hθ s', hsk]
    have hres : restrictCoords (cwActiveCoords k) (cwU k s) =
        restrictCoords (cwActiveCoords k) (cwU k s') := by
      ext i; by_cases hi : i = k <;> simp [cwActiveCoords, cwU, hi, hsk]
    rw [(cwπParam_grad_log_eq k (θ k) s a_k).2, (cwπParam_grad_log_eq k (θ k) s' a_k).2,
      restrictCoords_smul, restrictCoords_smul, hin, hres]

/-- Any parameter family supported in `cwActiveCoords` yields `QExpDecayProp (2/31) (1/2)` and
`VExpDecayProp (66/31) (1/2)`. -/
lemma cw_expDecay_of_zero {θ : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ k : Fin 2, restrictCoords (cwActiveCoords k)ᶜ (θ k) = 0) :
    QExpDecayProp cwG cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
      (fun k ↦ cwπParam k (θ k)) (2 / 31) (1 / 2) ∧
      VExpDecayProp cwG cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun k ↦ cwπParam k (θ k)) (66 / 31) (1 / 2) := by
  have hloc : ∀ (k : Fin 2) (s s' : GlobalState cwS), s k = s' k →
      cwπParam k (θ k) s = cwπParam k (θ k) s' := fun k s s' hsk ↦ by
    have hlp := ((localPolicyAssm_def cwG cwπParam _ _ 0).mp cw_localPolicyAssm).1 k θ (hθ k)
      s s' fun j hj ↦ by
      rw [cw_ball_zero] at hj; simp only [Finset.mem_singleton] at hj; rw [hj, hsk]
    exact hlp
  have hpol : DobrushinPolicyAssm cwG (fun k ↦ cwπParam k (θ k)) (Real.log 2) 1 := by
    rw [dobrushinPolicyAssm_def]
    refine ⟨zero_le_one, (Real.log_pos (by norm_num)).le, fun k r s s' hs ↦ ?_⟩
    rw [hloc k s s' (hs k (self_mem_ball cwG k r)), ProbabilityTheory.probTvDist_self]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  have hQ := qExpDecay_of_dobrushin SimpleGraph.connected_top cwP cwR
    (γ := 1 / 4) (by norm_num) (by norm_num) cwP_dobrushin cwR_bounds
    (fun k ↦ cwπParam k (θ k)) hloc
  have hV := vExpDecay_of_dobrushin SimpleGraph.connected_top cwP cwR
    (γ := 1 / 4) (by norm_num) (by norm_num) cwP_dobrushin cwR_bounds
    (fun k ↦ cwπParam k (θ k)) hpol hloc
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp_neg2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, hexp2]; norm_num
  have hc_eq : (1 / 4 : ℝ) * (1 / 8) * Real.exp (Real.log 2) / (1 - 1 / 4 * (1 / 8)) = 2 / 31 := by
    rw [hexp2]; norm_num
  have hc'_eq : ((1 / 4 : ℝ) * (1 / 8) + max 1 1) * Real.exp (Real.log 2) /
      (1 - 1 / 4 * (1 / 8)) = 66 / 31 := by
    rw [hexp2]; norm_num
  rw [hc_eq, hexp_neg2] at hQ; rw [hc'_eq, hexp_neg2] at hV
  exact ⟨hQ, hV⟩

private lemma cw_optLocalValue_bounds (k : Fin 2) (s : GlobalState cwS) :
    7 / 6 ≤ optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s ∧
      optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s ≤ 4 / 3 := by
  have hlo : (fun _ : GlobalState cwS ↦ (7 / 6 : ℝ)) ≤
      ProbabilityTheory.optValue (globalTrans cwP) (fun s' a' ↦ cwR k (s' k) (a' k))
        (γ := 1 / 4) (by norm_num) (by norm_num) :=
    ProbabilityTheory.le_optValue_of_le_optBellmanOp _ _ (by norm_num) (by norm_num) fun x ↦ by
      rw [optBellmanOp_apply]
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (fun _ : Fin 2 ↦ (1 : Fin 2))))
      rw [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hx : 7 / 8 ≤ cwR k (x k) 1 := by simp [cwR]; split_ifs <;> norm_num
      linarith
  have hhi : ProbabilityTheory.optValue (globalTrans cwP) (fun s' a' ↦ cwR k (s' k) (a' k))
        (γ := 1 / 4) (by norm_num) (by norm_num) ≤ fun _ : GlobalState cwS ↦ (4 / 3 : ℝ) :=
    ProbabilityTheory.optValue_le_of_optBellmanOp_le _ _ (by norm_num) (by norm_num) fun x ↦ by
      rw [optBellmanOp_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      linarith [(cwR_bounds k (x k) (a k)).2]
  rw [optLocalValue_def]
  exact ⟨hlo s, hhi s⟩

/-- `optLocalQ` satisfies exponential decay `(2/31) * (1/2)^(rad+1)` and `MinInfluenceAssm` with
margin `Δ_min = 5/6`. -/
lemma cw_optLocalQ_bounds :
    (∀ (k : Fin 2) (rad : ℕ) (s s' : GlobalState cwS) (a a' : GlobalAction cwA),
      (∀ j ∈ ball cwG k rad, s j = s' j) →
      (∀ j ∈ ball cwG k rad, a j = a' j) →
      |optLocalQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s a -
          optLocalQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s' a'| ≤
        (2 / 31) * (1 / 2 : ℝ) ^ (rad + 1)) ∧
    MinInfluenceAssm (optLocalQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)) (5 / 6) := by
  have hgap_flip : ∀ (k : Fin 2) (s : GlobalState cwS) (a b : GlobalAction cwA),
      a k = 1 → b k = 0 →
      5 / 6 ≤ optLocalQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s a -
        optLocalQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s b := by
    intro k s a b ha hb
    rw [optLocalQ_def, optLocalQ_def, bellmanActionVal_def, bellmanActionVal_def]
    have hr_diff : cwR k (s k) (a k) - cwR k (s k) (b k) = 7 / 8 := by simp [cwR, ha, hb]
    have hsum1 : 7 / 6 ≤ ∑ s' : GlobalState cwS, (globalTrans cwP s a s').toReal *
        optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s' := by
      calc (7 / 6 : ℝ) = ∑ s' : GlobalState cwS, (globalTrans cwP s a s').toReal * (7 / 6) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (cw_optLocalValue_bounds k s').1 ENNReal.toReal_nonneg
    have hsum2 : ∑ s' : GlobalState cwS, (globalTrans cwP s b s').toReal *
        optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k s' ≤ 4 / 3 := by
      calc _ ≤ ∑ s' : GlobalState cwS, (globalTrans cwP s b s').toReal * (4 / 3) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (cw_optLocalValue_bounds k s').2 ENNReal.toReal_nonneg
        _ = 4 / 3 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    change (cwR k (s k) (a k) + (1 / 4 : ℝ) * ∑ s', _) - (cwR k (s k) (b k) + (1 / 4 : ℝ) * ∑ s', _)
      ≥ 5 / 6
    linarith
  refine ⟨fun k rad s s' a a' hs ha ↦ ?_, ?_⟩
  · by_cases hrad : rad = 0
    · subst hrad
      have hsk : s k = s' k := hs k (self_mem_ball cwG k 0)
      have hak : a k = a' k := ha k (self_mem_ball cwG k 0)
      rw [optLocalQ_def, optLocalQ_def, bellmanActionVal_def, bellmanActionVal_def, hsk, hak,
        add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hexp := abs_expectation_prodPMF_sub_le (fun i ↦ cwP i s a) (fun i ↦ cwP i s' a')
        (fun x ↦ cw_optLocalValue_bounds k x)
      have hosc : ∀ i : Fin 2, ProbabilityTheory.siteOsc
          (optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k) i ≤ 1 / 6 :=
        fun i ↦ ProbabilityTheory.siteOsc_le_of_forall (by norm_num) fun x y _ ↦ by
          rw [abs_le]; constructor <;>
            linarith [cw_optLocalValue_bounds k x, cw_optLocalValue_bounds k y]
      have htv_other : cwP (1 - k) s a = cwP (1 - k) s' a' := by
        have hkk : 1 - (1 - k) = k := cw_other_other k
        dsimp only [cwP]
        rw [hkk, hsk, hak]
      have htv_k : ProbabilityTheory.probTvDist (cwP k s a).toMeasure (cwP k s' a').toMeasure ≤
          1 / 16 := by
        dsimp only [cwP]; split_ifs
        · simp
        · exact tv_pStay_pFlip.le
        · rw [ProbabilityTheory.probTvDist_comm]; exact tv_pStay_pFlip.le
        · simp
      have hsum_le : ∑ i : Fin 2, ProbabilityTheory.probTvDist (cwP i s a).toMeasure
          (cwP i s' a').toMeasure * ProbabilityTheory.siteOsc
          (optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k) i ≤ 1 / 96 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hne : k ≠ 1 - k := (cw_other_ne k).symm
        have her : ∑ x ∈ Finset.univ.erase k, ProbabilityTheory.probTvDist (cwP x s a).toMeasure
            (cwP x s' a').toMeasure * ProbabilityTheory.siteOsc
            (optLocalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) k) x = 0 := by
          rw [Finset.sum_eq_single (1 - k)]
          · simp [htv_other]
          · intro j hj hne'; have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            rcases cw_fin2_eq_or_eq j k with rfl | rfl <;> contradiction
          · intro hn; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hn
        rw [her, add_zero]
        exact (mul_le_mul htv_k (hosc k) (ProbabilityTheory.siteOsc_nonneg _ k)
          (by norm_num)).trans (by norm_num)
      change (1 / 4 : ℝ) * |∑ x, (globalTrans cwP s a x).toReal * _ -
        ∑ x, (globalTrans cwP s' a' x).toReal * _| ≤ _
      rw [globalTrans_def, globalTrans_def]
      calc (1 / 4 : ℝ) * _ ≤ (1 / 4 : ℝ) * (1 / 96) :=
            mul_le_mul_of_nonneg_left (hexp.trans hsum_le) (by norm_num)
        _ ≤ (2 / 31) * (1 / 2 : ℝ) ^ (0 + 1) := by norm_num
    · have hs_all : s = s' := funext fun j ↦ hs j (by
        rw [mem_ball_iff, cwG_dist_eq]; split_ifs <;> omega)
      have ha_all : a = a' := funext fun j ↦ ha j (by
        rw [mem_ball_iff, cwG_dist_eq]; split_ifs <;> omega)
      rw [hs_all, ha_all, sub_self, abs_zero]
      positivity
  · rw [minInfluenceAssm_def]
    refine ⟨by norm_num, fun k s a a' ha ha'_not ↦ ?_⟩
    have hak : a k = 1 := by
      by_contra hne
      have ha0 : a k = 0 := by generalize a k = y at hne ⊢; fin_cases y <;> simp_all
      have hgt := hgap_flip k s (ProbabilityTheory.updateCoord a k 1) a
        (by simp) ha0
      linarith [ha (ProbabilityTheory.updateCoord a k 1)]
    have ha'k : a' k = 0 := by
      by_contra hne
      have ha'1 : a' k = 1 := by generalize a' k = y at hne ⊢; fin_cases y <;> simp_all
      exact ha'_not ⟨a, by rw [hak, ha'1], ha⟩
    have h56 := hgap_flip k s a a' hak ha'k
    exact h56.trans (le_abs_self _)

/-- Concentrability constant `κ' = 16` relative to uniform `cwν`. -/
lemma cw_cov_le_sixteen {d : ℕ} (π_star : ∀ _ : Fin 2, GlobalState cwS → PMF (Fin 2))
    (g : ∀ _ : Fin 2, GlobalState cwS → Fin 2 → EuclideanSpace ℝ (Fin d))
    (k : Fin 2) (u : EuclideanSpace ℝ (Fin d)) :
    localScoreCovQuad g
        (stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ) k u ≤
      16 * localScoreCovQuad g (fun sa ↦ (cwν sa).toReal) k u := by
  rw [localScoreCovQuad_def, localScoreCovQuad_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hd_le :
      stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ (s, a) ≤ 1 :=
    (Finset.single_le_sum
      (f := fun b ↦
        stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ (s, b))
      (fun b _ ↦
        stateActionDist_nonneg cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ (s, b))
      (Finset.mem_univ a)).trans ((Finset.single_le_sum
      (f := fun s' ↦ ∑ b,
        stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ (s', b))
      (fun s' _ ↦ Finset.sum_nonneg fun b _ ↦
        stateActionDist_nonneg cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ (s', b))
      (Finset.mem_univ s)).trans_eq (sum_stateActionDist_eq_one cwP (γ := 1 / 4)
      (by norm_num) (by norm_num) π_star cwμ))
  have hν_eq : 16 * (cwν (s, a)).toReal = 1 := by
    simp [cwν, ProbabilityTheory.uniformPMF_apply]
  have hmul :
      stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) π_star cwμ (s, a) ≤
        16 * (cwν (s, a)).toReal := by linarith
  calc _ ≤ (16 * (cwν (s, a)).toReal) * (inner ℝ (g k s (a k)) u) ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = 16 * ((cwν (s, a)).toReal * (inner ℝ (g k s (a k)) u) ^ 2) := by ring

/-- Uniform bound `16` on the target-state-action localized least-squares loss over `‖w k‖ ≤ 1`. -/
lemma cw_localizedLoss_dist_le_sixteen (θ w : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hw : ∀ k, ‖w k‖ ≤ 1) (k : Fin 2) :
    localizedLoss (localizedAdvantage cwG cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun j ↦ cwπParam j (θ j)) 0 cwμ cwν)
      (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ)
      (stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ) k (w k) ≤ 16 := by
  have hA_le : ∀ s a, |localizedAdvantage cwG cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
      (fun j ↦ cwπParam j (θ j)) 0 cwμ cwν k s a| ≤ 4 / 3 := fun s a ↦ by
    have h14 : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
    have hq : ∀ s' a', 0 ≤ localQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun j ↦ cwπParam j (θ j)) k s' a' ∧
        localQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
          (fun j ↦ cwπParam j (θ j)) k s' a' ≤ 4 / 3 := fun s' a' ↦ by
      have hq' := localQ_nonneg_and_le cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) cwR_bounds
        (fun j ↦ cwπParam j (θ j)) k s' a'
      rwa [h14] at hq'
    have hv : ∀ s', 0 ≤ localValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun j ↦ cwπParam j (θ j)) k s' ∧
        localValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
          (fun j ↦ cwπParam j (θ j)) k s' ≤ 4 / 3 := fun s' ↦ by
      have hv' := localValue_nonneg_and_le cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        cwR_bounds (fun j ↦ cwπParam j (θ j)) k s'
      rwa [h14] at hv'
    rw [localizedAdvantage_def, localizedQ_def, localizedValue_def, abs_le]
    have hq_nn : 0 ≤ ∑ sa' : GlobalState cwS × GlobalAction cwA, (cwν sa').toReal *
        localQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) (fun j ↦ cwπParam j (θ j)) k
          (ProbabilityTheory.spliceConfig (ball cwG k 0) s sa'.1)
          (ProbabilityTheory.spliceConfig (ball cwG k 0) a sa'.2) :=
      Finset.sum_nonneg fun sa' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq _ _).1
    have hv_nn : 0 ≤ ∑ s' : GlobalState cwS, (cwμ s').toReal *
        localValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) (fun j ↦ cwπParam j (θ j)) k
          (ProbabilityTheory.spliceConfig (ball cwG k 0) s s') :=
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hv _).1
    have hq_ub : ∑ sa' : GlobalState cwS × GlobalAction cwA, (cwν sa').toReal *
        localQ cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) (fun j ↦ cwπParam j (θ j)) k
          (ProbabilityTheory.spliceConfig (ball cwG k 0) s sa'.1)
          (ProbabilityTheory.spliceConfig (ball cwG k 0) a sa'.2) ≤ 4 / 3 :=
      (Finset.sum_le_sum fun sa' _ ↦
        mul_le_mul_of_nonneg_left (hq _ _).2 ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    have hv_ub : ∑ s' : GlobalState cwS, (cwμ s').toReal *
        localValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) (fun j ↦ cwπParam j (θ j)) k
          (ProbabilityTheory.spliceConfig (ball cwG k 0) s s') ≤ 4 / 3 :=
      (Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (hv _).2 ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    constructor <;> linarith
  rw [localizedLoss_def]
  calc ∑ s : GlobalState cwS, ∑ a : GlobalAction cwA,
        stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ (s, a) *
          (localizedAdvantage cwG cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
            (fun j ↦ cwπParam j (θ j)) 0 cwμ cwν k s a -
            inner ℝ (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ k s (a k))
              (w k)) ^ 2
      ≤ ∑ s : GlobalState cwS, ∑ a : GlobalAction cwA,
          stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ (s, a) * 16 := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left ?_ (stateActionDist_nonneg _ _ _ _ _ _)
        have hg_le : ‖localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ k s (a k)‖ ≤
            (5 / 2 : ℝ) := by
          rw [localizedScoreGrad_def, truncLocalScoreGrad_def, localScoreGrad_def]
          exact (norm_restrictCoords_le _ _).trans (cwπParam_grad_log_norm_le k (θ k) _ (a k))
        have hin : |inner ℝ (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ k s
            (a k)) (w k)| ≤ 5 / 2 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hg_le (hw k) (norm_nonneg _) (by norm_num)).trans (by norm_num))
        have habs : |localizedAdvantage cwG cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
            (fun j ↦ cwπParam j (θ j)) 0 cwμ cwν k s a -
            inner ℝ (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ k s (a k))
              (w k)| ≤ 4 :=
          (abs_sub _ _).trans (by linarith [hA_le s a])
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by norm_num)
    _ = 16 := by
        simp_rw [← Finset.sum_mul, sum_stateActionDist_eq_one, one_mul]

/-- Strictly positive initial suboptimality gap `5 / 12 ≤ V^{π⋆}(μ) - V^{(0)}(μ)` on the
coupled witness. -/
lemma cw_init_suboptimality_gap :
    5 / 12 ≤ expectedGlobalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ -
      expectedGlobalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun k ↦ cwπParam k (cwTheta0 k)) cwμ := by
  have hstar : ∀ k s, 7 / 6 ≤
      localValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar k s := fun k ↦ by
    rw [localValue_def]
    refine ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp _ _ (by norm_num)
      (by norm_num) _ fun x ↦ ?_
    rw [randPolicyBellmanOp_apply, globalPolicy_def]
    simp_rw [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [sum_prodPMF_mul_eval (fun j ↦ cwπStar j x) k
      (fun a_k ↦ cwR k (x k) a_k + 1 / 4 * (7 / 6))]
    have hp : (cwπStar k x 0).toReal = 0 ∧ (cwπStar k x 1).toReal = 1 := by
      simp [cwπStar, PMF.pure_apply]
    rw [Fin.sum_univ_two, hp.1, hp.2, zero_mul, zero_add, one_mul]
    have hr : 7 / 8 ≤ cwR k (x k) 1 := by simp [cwR]; split_ifs <;> norm_num
    linarith
  have hinit : ∀ k s,
      localValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun j ↦ cwπParam j (cwTheta0 j)) k s ≤ 3 / 4 := fun k ↦ by
    rw [localValue_def]
    refine ProbabilityTheory.randPolicyValue_le_of_randPolicyBellmanOp_le _ _ (by norm_num)
      (by norm_num) _ fun x ↦ ?_
    rw [randPolicyBellmanOp_apply, globalPolicy_def]
    simp_rw [bellmanActionVal_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [sum_prodPMF_mul_eval (fun j ↦ cwπParam j (cwTheta0 j) x) k
      (fun a_k ↦ cwR k (x k) a_k + 1 / 4 * (3 / 4))]
    have hp : ∀ b : Fin 2, (cwπParam k (cwTheta0 k) x b).toReal = 1 / 2 := fun b ↦ by
      rw [cwπParam, softmaxLocalPolicy_toReal_apply, Fin.sum_univ_two]
      simp [cwScore, cwTheta0]; norm_num
    rw [Fin.sum_univ_two, hp 0, hp 1]
    generalize x k = y
    fin_cases y <;> norm_num [cwR]
  have hE_star :
      7 / 6 ≤ expectedGlobalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ := by
    rw [expectedGlobalValue_def]
    calc (7 / 6 : ℝ) = ∑ s : GlobalState cwS, (cwμ s).toReal * (7 / 6) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (by
          simp only [globalValue_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two]
          linarith [hstar 0 s, hstar 1 s]) ENNReal.toReal_nonneg
  have hE_init : expectedGlobalValue cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
      (fun k ↦ cwπParam k (cwTheta0 k)) cwμ ≤ 3 / 4 := by
    rw [expectedGlobalValue_def]
    calc _ ≤ ∑ s : GlobalState cwS, (cwμ s).toReal * (3 / 4) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (by
            simp only [globalValue_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two]
            linarith [hinit 0 s, hinit 1 s]) ENNReal.toReal_nonneg
      _ = 3 / 4 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  linarith

/-- `cwTheta0` vanishes on inactive coordinates. -/
lemma cw_hθ₀_zero (k : Fin 2) :
    restrictCoords (cwActiveCoords k)ᶜ (cwTheta0 k) = 0 := by simp [cwTheta0]

/-- At `cwTheta0`, the joint policy equals the uniform global action distribution. -/
lemma cw_hπ_init (s : GlobalState cwS) :
    globalPolicy (fun k ↦ cwπParam k (cwTheta0 k)) s = uniformPMF (GlobalAction cwA) := by
  rw [← globalPolicy_uniformPMF (S := cwS) (A := cwA) s]
  congr 1; ext k a_k
  rw [cwπParam, softmaxLocalPolicy_def, gibbsPMF_apply, uniformPMF_apply]
  simp [cwScore, cwTheta0, gibbsWeight_def, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `cwπParam` assigns strictly positive probability to every action. -/
lemma cw_hπ_pos (k : Fin 2) (θ_k : EuclideanSpace ℝ (Fin 2)) (s : GlobalState cwS)
    (a_k : Fin 2) : cwπParam k θ_k s a_k ≠ 0 :=
  softmaxLocalPolicy_ne_zero cwScore (fun _ ↦ θ_k) k s a_k

/-- `1 < maxActionCard cwA`. -/
lemma cw_hmaxA : 1 < maxActionCard cwA := by
  rw [maxActionCard_def]
  have hcard : Fintype.card (cwA 0) = 2 := by simp
  exact lt_of_lt_of_le (by norm_num) (hcard ▸ Finset.le_sup' (fun k ↦ Fintype.card (cwA k))
    (Finset.mem_univ 0))

/-- `1 < Fintype.card (GlobalAction cwA)`. -/
lemma cw_hglobA : 1 < Fintype.card (GlobalAction cwA) := by simp

/-- Truncated score gradient `localizedScoreGrad` is fixed under
`restrictCoords (cwActiveCoords k)`. -/
lemma cw_hloc_g (θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (k : Fin 2)
    (s : GlobalState cwS) (a_k : Fin 2) :
    restrictCoords (cwActiveCoords k)
        (localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ k s a_k) =
      localizedScoreGrad cwG cwActiveCoords cwπParam 0 cwSRef θ k s a_k := by
  rw [localizedScoreGrad_def, truncLocalScoreGrad_def, restrictCoords_idem]

/-- Exact outside-neighborhood log-policy gradient norm `ω_r = 1 / 4 > 0` at `cwTheta0`. -/
lemma cw_hω_out_theta0 (k : Fin 2) (s : GlobalState cwS) (a_k : Fin 2) :
    ‖restrictCoords (cwActiveCoords k)ᶜ
      (localScoreGrad cwπParam cwTheta0 k s a_k)‖ = 1 / 4 := by
  rw [localScoreGrad_def, (cwπParam_grad_log_eq k (cwTheta0 k) s a_k).2,
    restrictCoords_smul, norm_smul, Real.norm_eq_abs]
  have hphi0 : (Real.exp (inner ℝ (cwU k s) (cwTheta0 k)) -
      Real.exp (-inner ℝ (cwU k s) (cwTheta0 k))) /
      (Real.exp (-inner ℝ (cwU k s) (cwTheta0 k)) +
        Real.exp (inner ℝ (cwU k s) (cwTheta0 k))) = 0 := by simp [cwTheta0]
  have hsgn : |((if a_k = 1 then (1 : ℝ) else -1) - 0)| = 1 := by split_ifs <;> norm_num
  dsimp only
  rw [hphi0, hsgn, one_mul, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  fin_cases k
  · simp [cwActiveCoords, cwU]
  · simp [cwActiveCoords, cwU]

/-- Uniform bound `16` on `fullAgentLoss` at `cwTheta0` for any vector `w'` with `‖w' k‖ ≤ 1`. -/
lemma cw_hL_full_le_of_norm (w' : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hw' : ∀ k, ‖w' k‖ ≤ 1)
    (k : Fin 2) :
    fullAgentLoss (localAdvantage cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
        (fun j ↦ cwπParam j (cwTheta0 j)))
      (localScoreGrad cwπParam cwTheta0)
      (stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ) k (w' k) ≤ 16 := by
  rw [fullAgentLoss_def]
  calc ∑ s : GlobalState cwS, ∑ a : GlobalAction cwA,
        stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ (s, a) *
          (localAdvantage cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
            (fun j ↦ cwπParam j (cwTheta0 j)) k s a -
            inner ℝ (localScoreGrad cwπParam cwTheta0 k s (a k)) (w' k)) ^ 2
      ≤ ∑ s : GlobalState cwS, ∑ a : GlobalAction cwA,
          stateActionDist cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ (s, a) * 16 := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left ?_ (stateActionDist_nonneg cwP (γ := 1 / 4)
            (by norm_num) (by norm_num) cwπStar cwμ _)
        have hq := localQ_nonneg_and_le cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num) cwR_bounds
          (fun j ↦ cwπParam j (cwTheta0 j)) k s a
        have hv := localValue_nonneg_and_le cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
          cwR_bounds (fun j ↦ cwπParam j (cwTheta0 j)) k s
        have hA : |localAdvantage cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
            (fun j ↦ cwπParam j (cwTheta0 j)) k s a| ≤ 4 / 3 := by
          rw [localAdvantage_def, abs_le]
          constructor <;> linarith [hq.1, hq.2, hv.1, hv.2,
            show (1 : ℝ) / (1 - 1 / 4) = 4 / 3 by norm_num]
        have hg : ‖localScoreGrad cwπParam cwTheta0 k s (a k)‖ ≤ 5 / 2 := by
          rw [localScoreGrad_def]
          exact cwπParam_grad_log_norm_le k (cwTheta0 k) s (a k)
        have hin : |inner ℝ (localScoreGrad cwπParam cwTheta0 k s (a k)) (w' k)| ≤ 5 / 2 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hg (hw' k) (norm_nonneg _) (by norm_num)).trans (by norm_num))
        rw [← sq_abs]
        have habs : |localAdvantage cwP cwR (γ := 1 / 4) (by norm_num) (by norm_num)
            (fun j ↦ cwπParam j (cwTheta0 j)) k s a -
            inner ℝ (localScoreGrad cwπParam cwTheta0 k s (a k)) (w' k)| ≤ 4 :=
          (abs_sub _ _).trans (by linarith [hA, hin])
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by norm_num)
    _ = 16 := by
        simp_rw [← Finset.sum_mul,
          sum_stateActionDist_eq_one cwP (γ := 1 / 4) (by norm_num) (by norm_num) cwπStar cwμ,
          one_mul]

end CoupledWitnessConstruction

end Papers.arxiv_2109_11692
