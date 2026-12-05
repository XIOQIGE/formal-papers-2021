module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.BellmanValue
import Mathlib.Topology.Order.Compact

/-!
# Uniform Lyapunov Weights and Rectangular-Policy Bellman Contraction Engine

This module provides the uniform Lyapunov weight construction and weighted Bellman contraction
engine supporting Sections VI–X of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2109.03307».exists_lyapunov_weight_of_forall_pure`,
  `Papers.«arxiv-2109.03307».forall_policy_isTabooTransientOn_iff_forall_pure`
* `Papers.«arxiv-2109.03307».rectPolicySet`, `Papers.«arxiv-2109.03307».rectBellmanOp`,
  `Papers.«arxiv-2109.03307».rectEval_bddBelow`,
  `Papers.«arxiv-2109.03307».rectBellmanOp_eq_iInf_pmf`,
  `Papers.«arxiv-2109.03307».rectBellmanOp_le`,
  `Papers.«arxiv-2109.03307».exists_policy_attain_rectBellmanOp`,
  `Papers.«arxiv-2109.03307».rectBellmanOp_spec`,
  `Papers.«arxiv-2109.03307».rectBellmanOp_sSup_coord`,
  `Papers.«arxiv-2109.03307».isClosed_image_pmf_univ`,
  `Papers.«arxiv-2109.03307».exists_pure_policy_attain_rectBellmanOp_univ`

## Source correspondence

* `\label{Lemma.RLAlgorithms}`, `\label{SupremumValueunction}`, `\label{Eq.IterativeBellaman0}`,
  `\label{Eq.IterativeBellaman}` — contraction engine (`exists_lyapunov_weight_of_forall_pure`,
  `forall_policy_isTabooTransientOn_iff_forall_pure`, `rectBellmanOp`, `rectBellmanOp_spec`,
  `rectBellmanOp_sSup_coord`, `exists_pure_policy_attain_rectBellmanOp_univ`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

private theorem tendsto_matrix_entries_iff {α m n R : Type*} [TopologicalSpace R] {l : Filter α}
    {f : α → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (M i j)) := by
  refine ⟨fun h i j ↦ (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h, fun h ↦ ?_⟩
  exact continuous_id.matrixOf.continuousAt.tendsto.comp
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j)

/-! ### Uniform Lyapunov Weight & Rectangular-Policy Bellman Contraction Engine -/

section LyapunovAndRectBellman

/-- Existence of a strict Lyapunov weight `w ≥ 1` and contraction rate `γ ∈ [0, 1)` on finite `H`
whenever every deterministic stationary policy is taboo-transient on `H`. -/
theorem exists_lyapunov_weight_of_forall_pure {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [Finite U] [Nonempty U]
    (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) :
    ∃ (w : H → ℝ) (γ : ℝ), (∀ i, 1 ≤ w i) ∧ 0 ≤ γ ∧ γ < 1 ∧
      ∀ (i : H) (u : U), ∑ j : H, (P_c i.1 u j.1).toReal * w j ≤ γ * w i := by
  classical
  cases nonempty_fintype U
  let extD : (H → U) → (X → U) :=
    fun g x ↦ if hx : x ∈ H then g ⟨x, hx⟩ else Classical.arbitrary U
  let extP : (H → U) → Policy X U := fun g ↦ purePolicy (extD g)
  have hT : ∀ g : H → U, IsTabooTransientOn (inducedTransition P_c (extP g)) H :=
    fun g ↦ hd (extD g)
  let V : (H → U) → H → ℝ := fun g ↦ mdpGreenOp P_c H (extP g) *ᵥ onesVec H
  let Φ : (H → U) → ℝ := fun g ↦ ∑ i : H, V g i
  obtain ⟨gStar, _, hgStar⟩ := Finset.exists_max_image (Finset.univ : Finset (H → U)) Φ
    Finset.univ_nonempty
  let w : H → ℝ := V gStar
  have hw_eq : w = onesVec H + mdpTabooMatrix P_c H (extP gStar) *ᵥ w :=
    (eq_add_mdpTabooMatrix_mulVec_iff (hT gStar)).2 rfl
  have hw_ge_one : ∀ i : H, 1 ≤ w i := fun i ↦ by
    have hnn : 0 ≤ mdpTabooMatrix P_c H (extP gStar) *ᵥ w :=
      mdpTabooMatrix_mulVec_nonneg P_c H (extP gStar)
        (mdpGreenOp_mulVec_nonneg P_c H (extP gStar) (onesVec_nonneg H))
    have hi := congrFun hw_eq i
    rw [Pi.add_apply, onesVec_apply] at hi
    have h0 : (0 : ℝ) ≤ (mdpTabooMatrix P_c H (extP gStar) *ᵥ w) i := hnn i
    linarith
  have hbell : ∀ (i : H) (u : U), 1 + ∑ j : H, (P_c i.1 u j.1).toReal * w j ≤ w i := by
    intro i₀ u₀; by_contra! hlt
    let g' : H → U := Function.update gStar i₀ u₀
    have hQ' : ∀ (i j : H), mdpTabooMatrix P_c H (extP g') i j = (P_c i.1 (g' i) j.1).toReal :=
      fun i j ↦ by
        rw [mdpTabooMatrix_apply]; dsimp only [extP]; rw [inducedTransition_purePolicy]
        simp [extD, i.2]
    have hQStar : ∀ (i j : H),
        mdpTabooMatrix P_c H (extP gStar) i j = (P_c i.1 (gStar i) j.1).toReal := fun i j ↦ by
      rw [mdpTabooMatrix_apply]; dsimp only [extP]; rw [inducedTransition_purePolicy]
      simp [extD, i.2]
    let δ : H → ℝ := onesVec H + mdpTabooMatrix P_c H (extP g') *ᵥ w - w
    have hδ_nonneg : ∀ i : H, 0 ≤ δ i := fun i ↦ by
      simp only [δ, Pi.sub_apply, Pi.add_apply, onesVec_apply, Matrix.mulVec, dotProduct, hQ']
      by_cases hi : i = i₀
      · subst hi; simp only [g', Function.update_self]; linarith
      · simp only [g', Function.update_of_ne hi]
        have hi_eq := congrFun hw_eq i
        simp only [Pi.add_apply, onesVec_apply, Matrix.mulVec, dotProduct, hQStar] at hi_eq
        linarith
    have hδ_pos : 0 < δ i₀ := by
      simp only [δ, Pi.sub_apply, Pi.add_apply, onesVec_apply, Matrix.mulVec, dotProduct, hQ', g',
        Function.update_self]
      linarith
    have hlap : mdpLaplacian P_c H (extP g') *ᵥ w = onesVec H - δ := by
      rw [mdpLaplacian_mulVec]; ext i; simp only [δ, Pi.sub_apply, Pi.add_apply]; ring
    have hV' : V g' = w + mdpGreenOp P_c H (extP g') *ᵥ δ := by
      have hw' : w = mdpGreenOp P_c H (extP g') *ᵥ (onesVec H - δ) :=
        (mdpLaplacian_mulVec_eq_iff (hT g')).1 hlap
      rw [hw', Matrix.mulVec_sub]; dsimp only [V]; ring
    have hGdiag : 1 ≤ mdpGreenOp P_c H (extP g') i₀ i₀ := by
      have hG1 := congrFun (congrFun (mdpGreenOp_eq_one_add_mdpTabooMatrix_mul (hT g')) i₀) i₀
      rw [Matrix.add_apply, Matrix.one_apply_eq] at hG1
      have hm_nn : 0 ≤ (mdpTabooMatrix P_c H (extP g') * mdpGreenOp P_c H (extP g')) i₀ i₀ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (mdpTabooMatrix_nonneg P_c H (extP g') i₀ k) (mdpGreenOp_nonneg P_c H (extP g') k i₀)
      linarith
    have hGδ_pos : 0 < (mdpGreenOp P_c H (extP g') *ᵥ δ) i₀ := by
      rw [Matrix.mulVec, dotProduct]
      have hle : mdpGreenOp P_c H (extP g') i₀ i₀ * δ i₀ ≤
          ∑ j : H, mdpGreenOp P_c H (extP g') i₀ j * δ j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (mdpGreenOp_nonneg P_c H (extP g') i₀ j)
          (hδ_nonneg j)) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le (by nlinarith) hle
    have hGδ_nn : ∀ i : H, 0 ≤ (mdpGreenOp P_c H (extP g') *ᵥ δ) i :=
      mdpGreenOp_mulVec_nonneg P_c H (extP g') hδ_nonneg
    have hΦ_gt : Φ gStar < Φ g' := by
      dsimp only [Φ]
      simp_rw [hV', Pi.add_apply, Finset.sum_add_distrib]
      have hsum_pos : 0 < ∑ i : H, (mdpGreenOp P_c H (extP g') *ᵥ δ) i :=
        lt_of_lt_of_le hGδ_pos (Finset.single_le_sum (fun j _ ↦ hGδ_nn j) (Finset.mem_univ i₀))
      linarith
    exact (not_le_of_gt hΦ_gt) (hgStar g' (Finset.mem_univ g'))
  by_cases hH : Nonempty H
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    have hM_ge : ∀ i : H, w i ≤ M := fun i ↦ Finset.le_sup' w (Finset.mem_univ i)
    have hM1 : 1 ≤ M := (hw_ge_one (Classical.arbitrary H)).trans (hM_ge (Classical.arbitrary H))
    refine ⟨w, 1 - 1 / M, hw_ge_one, ?_, ?_, fun i u ↦ ?_⟩
    · have : 1 / M ≤ 1 := div_le_one_of_le₀ hM1 (by positivity)
      linarith
    · have : 0 < 1 / M := by positivity
      linarith
    · have h1 : ∑ j : H, (P_c i.1 u j.1).toReal * w j ≤ w i - 1 := by linarith [hbell i u]
      have h2 : w i - 1 = (1 - 1 / w i) * w i := by
        have hne : w i ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hw_ge_one i))
        field_simp
      have h3 : 1 - 1 / w i ≤ 1 - 1 / M := by
        have hdiv : 1 / M ≤ 1 / w i :=
          one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hw_ge_one i)) (hM_ge i)
        linarith
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (by linarith [hw_ge_one i]))
  · refine ⟨fun i ↦ False.elim (hH ⟨i⟩), 0, fun i ↦ False.elim (hH ⟨i⟩), le_rfl, zero_lt_one,
      fun i _ ↦ False.elim (hH ⟨i⟩)⟩

/-- All policies are taboo-transient on finite `H` iff all deterministic policies are. -/
theorem forall_policy_isTabooTransientOn_iff_forall_pure {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [Finite U] [Nonempty U] (P_c : X → U → PMF X) (H : Set X) :
    (∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) H) ↔
      (∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) := by
  classical
  refine ⟨fun h d ↦ h (purePolicy d), fun hd π ↦ ?_⟩
  cases nonempty_fintype X; cases nonempty_fintype U; cases nonempty_fintype H
  obtain ⟨w, γ, hw1, hγ0, hγ1, hlyap⟩ := exists_lyapunov_weight_of_forall_pure P_c H hd
  have hQ_w : ∀ i : H, (mdpTabooMatrix P_c H π *ᵥ w) i ≤ γ * w i := fun i ↦ by
    calc
      (mdpTabooMatrix P_c H π *ᵥ w) i
          = ∑ j : H, (∑ u : U, policyMatrix π i.1 u * (P_c i.1 u j.1).toReal) * w j := by
            simp_rw [Matrix.mulVec, dotProduct, mdpTabooMatrix_apply_sum]
      _ = ∑ u : U, policyMatrix π i.1 u * ∑ j : H, (P_c i.1 u j.1).toReal * w j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ ≤ ∑ u : U, policyMatrix π i.1 u * (γ * w i) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hlyap i u)
              (policyMatrix_nonneg π i.1 u)
      _ = (∑ u : U, policyMatrix π i.1 u) * (γ * w i) := (Finset.sum_mul _ _ _).symm
      _ = γ * w i := by rw [sum_policyMatrix_row, one_mul]
  have hpow_w : ∀ (k : ℕ) (i : H), ((mdpTabooMatrix P_c H π ^ k) *ᵥ w) i ≤ γ ^ k * w i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro i; rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
      calc
        (mdpTabooMatrix P_c H π *ᵥ ((mdpTabooMatrix P_c H π ^ k) *ᵥ w)) i
            ≤ (mdpTabooMatrix P_c H π *ᵥ (fun j ↦ γ ^ k * w j)) i :=
              mdpTabooMatrix_mulVec_mono P_c H π ih i
        _ = γ ^ k * (mdpTabooMatrix P_c H π *ᵥ w) i := by
              simp_rw [Matrix.mulVec, dotProduct, mul_left_comm, ← Finset.mul_sum]
        _ ≤ γ ^ k * (γ * w i) := mul_le_mul_of_nonneg_left (hQ_w i) (pow_nonneg hγ0 k)
        _ = (γ * γ ^ k) * w i := by ring
  rw [isTabooTransientOn_iff_tendsto_tabooMatrix_pow_zero, tendsto_matrix_entries_iff]
  intro i j
  have hle : ∀ k : ℕ, (tabooMatrix (inducedTransition P_c π) H ^ k) i j ≤ γ ^ k * w i := fun k ↦ by
    have hnn : 0 ≤ (mdpTabooMatrix P_c H π ^ k) i j := by
      rw [mdpTabooMatrix_def]; exact tabooMatrix_pow_nonneg _ H k i j
    have h1 : (mdpTabooMatrix P_c H π ^ k) i j ≤ (mdpTabooMatrix P_c H π ^ k) i j * w j :=
      le_mul_of_one_le_right hnn (hw1 j)
    have h2 : (mdpTabooMatrix P_c H π ^ k) i j * w j ≤ ((mdpTabooMatrix P_c H π ^ k) *ᵥ w) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (f := fun m : H ↦ (mdpTabooMatrix P_c H π ^ k) i m * w m)
        (fun m _ ↦ mul_nonneg (by rw [mdpTabooMatrix_def]; exact tabooMatrix_pow_nonneg _ H k i m)
          (by linarith [hw1 m]))
        (Finset.mem_univ j)
    rw [← mdpTabooMatrix_def]
    exact (h1.trans h2).trans (hpow_w k i)
  have hlim : Tendsto (fun k : ℕ ↦ γ ^ k * w i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (w i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ tabooMatrix_pow_nonneg _ H k i j) hle

/-- Set of policies whose action law at each `i ∈ H` lies in `S i`. -/
def rectPolicySet {X U : Type*} {H : Set X} (S : H → Set (PMF U)) : Set (Policy X U) :=
  {π | ∀ i : H, π i.1 ∈ S i}
theorem rectPolicySet_def {X U : Type*} {H : Set X} (S : H → Set (PMF U)) :
    rectPolicySet S = {π | ∀ i : H, π i.1 ∈ S i} := by rfl
@[simp, grind =] theorem mem_rectPolicySet_iff {X U : Type*} {H : Set X} (S : H → Set (PMF U))
    (π : Policy X U) : π ∈ rectPolicySet S ↔ ∀ i : H, π i.1 ∈ S i := by rfl

/-- Rectangular Bellman operator `T_S(V)(i) = ⨅ π : Π_S, (r_π(i) + (Q(π) *ᵥ V)(i))`. -/
def rectBellmanOp {X U : Type*} [Fintype U] (P_c : X → U → PMF X) {H : Set X} [Fintype H]
    (r : U → H → ℝ) (S : H → Set (PMF U)) (V : H → ℝ) (i : H) : ℝ :=
  ⨅ π : ↥(rectPolicySet S),
    (∑ u : U, (π.1 i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π.1 *ᵥ V) i)
theorem rectBellmanOp_def {X U : Type*} [Fintype U] (P_c : X → U → PMF X) {H : Set X} [Fintype H]
    (r : U → H → ℝ) (S : H → Set (PMF U)) (V : H → ℝ) (i : H) :
    rectBellmanOp P_c r S V i = ⨅ π : ↥(rectPolicySet S),
      (∑ u : U, (π.1 i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π.1 *ᵥ V) i) := by rfl

private theorem rectEval_eq_local {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    {H : Set X} [Fintype H] (r : U → H → ℝ) (V : H → ℝ) (π : Policy X U) (i : H) :
    ∑ u : U, (π i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π *ᵥ V) i =
      ∑ u : U, (π i.1 u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [mdpTabooMatrix_apply_sum, policyMatrix_apply, Finset.sum_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private theorem rectEval_lower_bound {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    {H : Set X} [Fintype H] (r : U → H → ℝ) (V : H → ℝ) (i : H) (p : PMF U) :
    -(∑ u : U, |r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j|) ≤
      ∑ u : U, (p u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hle1 : (p u).toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p u)
  nlinarith [ENNReal.toReal_nonneg (a := p u),
    neg_abs_le (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j),
    abs_nonneg (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j)]

/-- Lower bound showing pointwise Bellman evaluation is bounded below on `PMF U`. -/
theorem rectEval_bddBelow {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    {H : Set X} [Fintype H] (r : U → H → ℝ) (V : H → ℝ) (i : H) :
    BddBelow (Set.range fun p : PMF U ↦
      ∑ u : U, (p u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j)) :=
  ⟨_, by rintro _ ⟨p, rfl⟩; exact rectEval_lower_bound P_c r V i p⟩

private theorem rectPolicySet_nonempty {X U : Type*} [Nonempty U] {H : Set X}
    {S : H → Set (PMF U)} (hSne : ∀ i : H, (S i).Nonempty) :
    (rectPolicySet S).Nonempty := by
  classical
  refine ⟨fun x ↦ if hx : x ∈ H then (hSne ⟨x, hx⟩).some else PMF.pure (Classical.arbitrary U),
    fun i ↦ ?_⟩
  simp only [i.2, ↓reduceDIte]; exact (hSne i).some_mem

/-- Locality of `rectBellmanOp`: optimization at state `i ∈ H` reduces to `S i`. -/
theorem rectBellmanOp_eq_iInf_pmf {X U : Type*} [Fintype U] [Nonempty U] (P_c : X → U → PMF X)
    {H : Set X} [Fintype H] (r : U → H → ℝ) {S : H → Set (PMF U)}
    (hSne : ∀ i : H, (S i).Nonempty) (V : H → ℝ) (i : H) :
    rectBellmanOp P_c r S V i =
      ⨅ p : ↥(S i), ∑ u : U, (p.1 u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j) := by
  classical
  have : Nonempty ↥(rectPolicySet S) := (rectPolicySet_nonempty hSne).to_subtype
  have : Nonempty ↥(S i) := (hSne i).to_subtype
  have hb : BddBelow (Set.range fun p : ↥(S i) ↦
      ∑ u : U, (p.1 u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j)) :=
    ⟨_, by rintro _ ⟨p, rfl⟩; exact rectEval_lower_bound P_c r V i p.1⟩
  have hbR : BddBelow (Set.range fun q : ↥(rectPolicySet S) ↦
      ∑ u : U, (q.1 i.1 u).toReal * r u i + (mdpTabooMatrix P_c H q.1 *ᵥ V) i) :=
    ⟨_, by
      rintro _ ⟨q, rfl⟩; dsimp only; rw [rectEval_eq_local]
      exact rectEval_lower_bound P_c r V i (q.1 i.1)⟩
  rw [rectBellmanOp_def]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p ↦ ?_
    let π : Policy X U := fun x ↦
      if hx : x ∈ H then (if ⟨x, hx⟩ = i then p.1 else (hSne ⟨x, hx⟩).some)
      else PMF.pure (Classical.arbitrary U)
    have hπ : π ∈ rectPolicySet S := fun j ↦ by
      simp only [π, j.2, ↓reduceDIte]; split_ifs with hj
      · exact hj ▸ p.2
      · exact (hSne j).some_mem
    have hpi : π i.1 = p.1 := by simp [π, i.2]
    exact (ciInf_le hbR ⟨π, hπ⟩).trans_eq (by dsimp; rw [rectEval_eq_local, hpi])
  · refine le_ciInf fun q ↦ ?_
    rw [rectEval_eq_local]
    exact ciInf_le hb ⟨q.1 i.1, q.2 i⟩

theorem rectBellmanOp_le {X U : Type*} [Fintype U] (P_c : X → U → PMF X) {H : Set X} [Fintype H]
    (r : U → H → ℝ) {S : H → Set (PMF U)} (V : H → ℝ) {π : Policy X U}
    (hπ : π ∈ rectPolicySet S) (i : H) :
    rectBellmanOp P_c r S V i ≤
      ∑ u : U, (π i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π *ᵥ V) i := by
  rw [rectBellmanOp_def]
  have hbR : BddBelow (Set.range fun q : ↥(rectPolicySet S) ↦
      ∑ u : U, (q.1 i.1 u).toReal * r u i + (mdpTabooMatrix P_c H q.1 *ᵥ V) i) :=
    ⟨_, by
      rintro _ ⟨q, rfl⟩; dsimp only; rw [rectEval_eq_local]
      exact rectEval_lower_bound P_c r V i (q.1 i.1)⟩
  exact ciInf_le hbR ⟨π, hπ⟩

/-- Simultaneous attainment of `rectBellmanOp` when each `S i` is nonempty and closed in `ℝ^U`. -/
theorem exists_policy_attain_rectBellmanOp {X U : Type*} [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) {H : Set X} [Fintype H] (r : U → H → ℝ) {S : H → Set (PMF U)}
    (hSne : ∀ i : H, (S i).Nonempty)
    (hScl : ∀ i : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' S i))
    (V : H → ℝ) :
    ∃ π ∈ rectPolicySet S, ∀ i : H,
      rectBellmanOp P_c r S V i =
        ∑ u : U, (π i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π *ᵥ V) i := by
  classical
  let emb : PMF U → (U → ℝ) := fun p u ↦ (p u).toReal
  have hcomp : ∀ i : H, IsCompact (emb '' S i) := fun i ↦ by
    refine IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) (hScl i) ?_
    rintro _ ⟨p, _, rfl⟩ u _
    exact ⟨ENNReal.toReal_nonneg, by
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p u)⟩
  have hmin : ∀ i : H, ∃ p ∈ S i, ∀ q ∈ S i,
      (∑ u : U, (p u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j)) ≤
        ∑ u : U, (q u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j) := fun i ↦ by
    let f : (U → ℝ) → ℝ := fun α ↦ ∑ u : U, α u * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * V j)
    have hf : Continuous f := by fun_prop
    obtain ⟨α, hα_mem, hα_min⟩ := (hcomp i).exists_isMinOn ((hSne i).image emb) hf.continuousOn
    rcases hα_mem with ⟨p, hp, rfl⟩
    exact ⟨p, hp, fun q hq ↦ hα_min ⟨q, hq, rfl⟩⟩
  choose pStar hpStar_mem hpStar_min using hmin
  let πStar : Policy X U :=
    fun x ↦ if hx : x ∈ H then pStar ⟨x, hx⟩ else PMF.pure (Classical.arbitrary U)
  have hπStar : πStar ∈ rectPolicySet S := fun i ↦ by
    simp only [πStar, i.2, ↓reduceDIte]; exact hpStar_mem i
  refine ⟨πStar, hπStar, fun i ↦ ?_⟩
  refine le_antisymm (rectBellmanOp_le P_c r V hπStar i) ?_
  rw [rectBellmanOp_eq_iInf_pmf P_c r hSne V i]
  have : Nonempty ↥(S i) := (hSne i).to_subtype
  refine le_ciInf fun q ↦ ?_
  rw [rectEval_eq_local]
  simpa [πStar, i.2] using hpStar_min i q.1 q.2

section RectContraction

variable {X U : Type*} [Fintype U]

private lemma abs_rectBellmanOp_sub_le [Nonempty U] {H : Set X} [Fintype H]
    (P_c : X → U → PMF X) (r : U → H → ℝ) {S : H → Set (PMF U)}
    (hSne : ∀ i : H, (S i).Nonempty)
    (hScl : ∀ i : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' S i))
    {w : H → ℝ} {γ : ℝ} (hw1 : ∀ i, 1 ≤ w i)
    (hlyap : ∀ i u, ∑ j : H, (P_c i.1 u j.1).toReal * w j ≤ γ * w i)
    {M : ℝ} {V₁ V₂ : H → ℝ} (hM : ∀ j : H, |V₁ j - V₂ j| ≤ M * w j) (i : H) :
    |rectBellmanOp P_c r S V₁ i - rectBellmanOp P_c r S V₂ i| ≤ γ * M * w i := by
  have hstep : ∀ U₁ U₂ : H → ℝ, (∀ j : H, |U₁ j - U₂ j| ≤ M * w j) →
      rectBellmanOp P_c r S U₁ i - rectBellmanOp P_c r S U₂ i ≤ γ * M * w i := by
    intro U₁ U₂ hU
    obtain ⟨π₂, hπ₂, hπ₂_eq⟩ := exists_policy_attain_rectBellmanOp P_c r hSne hScl U₂
    have hle₁ := rectBellmanOp_le P_c r U₁ hπ₂ i
    have hQ : (mdpTabooMatrix P_c H π₂ *ᵥ (U₁ - U₂)) i ≤ γ * M * w i := by
      calc
        (mdpTabooMatrix P_c H π₂ *ᵥ (U₁ - U₂)) i
            ≤ ∑ j : H, mdpTabooMatrix P_c H π₂ i j * |U₁ j - U₂ j| := by
              rw [Matrix.mulVec, dotProduct]
              exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _)
                (mdpTabooMatrix_nonneg P_c H π₂ i j)
        _ ≤ ∑ j : H, mdpTabooMatrix P_c H π₂ i j * (M * w j) := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hU j)
                (mdpTabooMatrix_nonneg P_c H π₂ i j)
        _ = M * ∑ u : U, policyMatrix π₂ i.1 u * ∑ j : H, (P_c i.1 u j.1).toReal * w j := by
              rw [Finset.sum_congr rfl fun j _ ↦ by rw [mdpTabooMatrix_apply_sum, Finset.sum_mul]]
              rw [Finset.sum_comm, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ M * ∑ u : U, policyMatrix π₂ i.1 u * (γ * w i) := by
              have hM0 : 0 ≤ M := by
                have := (abs_nonneg (U₁ i - U₂ i)).trans (hU i)
                have hwi : 0 < w i := lt_of_lt_of_le zero_lt_one (hw1 i)
                exact nonneg_of_mul_nonneg_left this hwi
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_left (hlyap i u) (policyMatrix_nonneg π₂ i.1 u)) hM0
        _ = γ * M * w i := by
              rw [← Finset.sum_mul, sum_policyMatrix_row, one_mul]; ring
    have hsub : (∑ u : U, (π₂ i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π₂ *ᵥ U₁) i) -
        (∑ u : U, (π₂ i.1 u).toReal * r u i + (mdpTabooMatrix P_c H π₂ *ᵥ U₂) i) =
        (mdpTabooMatrix P_c H π₂ *ᵥ (U₁ - U₂)) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
    linarith [hπ₂_eq i]
  exact abs_sub_le_iff.2 ⟨hstep V₁ V₂ hM, hstep V₂ V₁ fun j ↦ by rw [abs_sub_comm]; exact hM j⟩

private lemma iterate_rectBellmanOp_contraction [Nonempty U] {H : Set X} [Fintype H]
    (P_c : X → U → PMF X) (r : U → H → ℝ) {S : H → Set (PMF U)}
    (hSne : ∀ i : H, (S i).Nonempty)
    (hScl : ∀ i : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' S i))
    {w : H → ℝ} {γ : ℝ} (hw1 : ∀ i, 1 ≤ w i)
    (hlyap : ∀ i u, ∑ j : H, (P_c i.1 u j.1).toReal * w j ≤ γ * w i)
    [Nonempty H] (V₁ V₂ : H → ℝ) (n : ℕ) :
    ∀ i : H, |(rectBellmanOp P_c r S)^[n] V₁ i - (rectBellmanOp P_c r S)^[n] V₂ i| ≤
      γ ^ n * (Finset.univ.sup' Finset.univ_nonempty fun j : H ↦ |V₁ j - V₂ j| / w j) * w i := by
  let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : H ↦ |V₁ j - V₂ j| / w j
  have hM₀ : ∀ j : H, |V₁ j - V₂ j| ≤ M₀ * w j := fun j ↦ by
    have hwi : 0 < w j := lt_of_lt_of_le zero_lt_one (hw1 j)
    exact (div_le_iff₀ hwi).1 (Finset.le_sup' (fun k : H ↦ |V₁ k - V₂ k| / w k) (Finset.mem_univ j))
  induction n with
  | zero => simpa using hM₀
  | succ n ih =>
    intro i; simp only [Function.iterate_succ_apply']
    have hM' : ∀ j : H, |(rectBellmanOp P_c r S)^[n] V₁ j - (rectBellmanOp P_c r S)^[n] V₂ j| ≤
        (γ ^ n * M₀) * w j := fun j ↦ by simpa [mul_assoc] using ih j
    have hstep := abs_rectBellmanOp_sub_le P_c r hSne hScl hw1 hlyap hM' i
    simpa [pow_succ', mul_assoc] using hstep

/-- Existence, uniqueness, policy-Green formula, simultaneous attainment, value-iteration
convergence, and LP supremum characterization for `rectBellmanOp`. -/
theorem rectBellmanOp_spec [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [DecidableEq X] [Nonempty U] {H : Set X} [Fintype H]
    (P_c : X → U → PMF X) (r : U → H → ℝ) {S : H → Set (PMF U)}
    (hSne : ∀ i : H, (S i).Nonempty)
    (hScl : ∀ i : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' S i))
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) :
    let VStar : H → ℝ := fun i ↦ ⨅ π : ↥(rectPolicySet S),
      (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i
    (VStar = rectBellmanOp P_c r S VStar ∧
      ∀ V : H → ℝ, V = rectBellmanOp P_c r S V → V = VStar) ∧
    (∃ πStar ∈ rectPolicySet S,
      VStar = mdpGreenOp P_c H πStar *ᵥ fun j ↦ ∑ u : U, (πStar j.1 u).toReal * r u j) ∧
    (∀ V₀ : H → ℝ, Tendsto (fun n ↦ (rectBellmanOp P_c r S)^[n] V₀) atTop (𝓝 VStar)) ∧
    IsGreatest {V : H → ℝ | ∀ π ∈ rectPolicySet S,
      mdpLaplacian P_c H π *ᵥ V ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j} VStar := by
  classical
  cases nonempty_fintype X
  have hTall : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) H :=
    (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd
  intro VStar
  by_cases hH : Nonempty H
  · obtain ⟨w, γ, hw1, hγ0, hγ1, hlyap⟩ := exists_lyapunov_weight_of_forall_pure P_c H hd
    let T := rectBellmanOp P_c r S
    let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : H ↦ |T 0 j - 0| / w j
    have hcauchy : ∀ i : H, CauchySeq fun n ↦ T^[n] 0 i := fun i ↦ by
      refine cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one hγ0 hγ1).mul_left (M₁ * w i)))
      rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply]
      have h := iterate_rectBellmanOp_contraction P_c r hSne hScl hw1 hlyap (T 0) 0 n i
      change |T^[n] (T 0) i - T^[n] 0 i| ≤ _ at h
      simp only [Pi.zero_apply, sub_zero] at h
      have hM₁ : M₁ = Finset.univ.sup' Finset.univ_nonempty fun j : H ↦ |T 0 j| / w j := by
        dsimp only [M₁]; simp only [sub_zero]
      rw [← hM₁] at h
      linarith
    choose VLim hVLim using fun i ↦ cauchySeq_tendsto_of_complete (hcauchy i)
    have hiter : ∀ V₀ : H → ℝ, Tendsto (fun n ↦ T^[n] V₀) atTop (𝓝 VLim) := fun V₀ ↦ by
      rw [tendsto_pi_nhds]; intro i
      let D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : H ↦ |V₀ j - 0| / w j
      have hbd : ∀ n : ℕ, |T^[n] V₀ i - T^[n] 0 i| ≤ γ ^ n * (D * w i) := fun n ↦ by
        have h := iterate_rectBellmanOp_contraction P_c r hSne hScl hw1 hlyap V₀ 0 n i
        change |T^[n] V₀ i - T^[n] 0 i| ≤ _ at h
        dsimp only [D]; rw [← mul_assoc]; exact h
      have hz : Tendsto (fun n : ℕ ↦ γ ^ n * (D * w i)) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (D * w i)
      have hdiff : Tendsto (fun n ↦ T^[n] V₀ i - T^[n] 0 i) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [neg_zero] using hz.neg) hz
          (fun n ↦ (abs_le.1 (hbd n)).1) (fun n ↦ (abs_le.1 (hbd n)).2)
      simpa using hdiff.add (hVLim i)
    have hfp : VLim = T VLim := by
      ext i
      have hsucc : Tendsto (fun n ↦ T (T^[n] 0) i) atTop (𝓝 (VLim i)) := by
        simpa only [← Function.iterate_succ_apply' T] using
          (tendsto_add_atTop_iff_nat 1).2 (hVLim i)
      have hT : Tendsto (fun n ↦ T (T^[n] 0) i) atTop (𝓝 (T VLim i)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (h := fun n ↦ (γ * w i) * ∑ j : H, |T^[n] 0 j - VLim j|)
          tendsto_const_nhds ?_ (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        · have hs : Tendsto (fun n ↦ ∑ j : H, |T^[n] 0 j - VLim j|) atTop (𝓝 0) := by
            rw [show (0 : ℝ) = ∑ _ : H, (0 : ℝ) by simp]
            exact tendsto_finsetSum Finset.univ fun j _ ↦
              tendsto_iff_norm_sub_tendsto_zero.1 (hVLim j)
          simpa using hs.const_mul (γ * w i)
        · let M_n := Finset.univ.sup' Finset.univ_nonempty fun j : H ↦ |T^[n] 0 j - VLim j| / w j
          have hMn_le : M_n ≤ ∑ j : H, |T^[n] 0 j - VLim j| :=
            Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
              (div_le_self (abs_nonneg _) (hw1 j)).trans
                (Finset.single_le_sum (f := fun x : H ↦ |T^[n] 0 x - VLim x|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
          have hM_mem : ∀ j : H, |T^[n] 0 j - VLim j| ≤ M_n * w j := fun j ↦
            (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hw1 j))).1
              (Finset.le_sup' (fun k : H ↦ |T^[n] 0 k - VLim k| / w k) (Finset.mem_univ j))
          have habs := abs_rectBellmanOp_sub_le P_c r hSne hScl hw1 hlyap hM_mem i
          rw [Real.norm_eq_abs]; nlinarith [mul_nonneg hγ0 (by linarith [hw1 i] : 0 ≤ w i)]
      exact tendsto_nhds_unique hsucc hT
    obtain ⟨πStar, hπStar_mem, hπStar_att⟩ :=
      exists_policy_attain_rectBellmanOp P_c r hSne hScl VLim
    have hVLim_πStar : VLim = mdpGreenOp P_c H πStar *ᵥ
        fun j ↦ ∑ u : U, (πStar j.1 u).toReal * r u j := by
      refine (eq_add_mdpTabooMatrix_mulVec_iff (hTall πStar)).1 ?_
      ext i; exact (congrFun hfp i).trans (hπStar_att i)
    have hVLim_le : ∀ π ∈ rectPolicySet S,
        VLim ≤ mdpGreenOp P_c H π *ᵥ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j := fun π hπ ↦ by
      have hlap_le : mdpLaplacian P_c H π *ᵥ VLim ≤
          fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j := fun j ↦ by
        rw [mdpLaplacian_mulVec, Pi.sub_apply, sub_le_iff_le_add]
        have hj := rectBellmanOp_le P_c r VLim hπ j
        have hfpj : VLim j = rectBellmanOp P_c r S VLim j := congrFun hfp j
        linarith
      calc
        VLim = mdpGreenOp P_c H π *ᵥ (mdpLaplacian P_c H π *ᵥ VLim) := by
          rw [Matrix.mulVec_mulVec, mdpGreenOp_mul_mdpLaplacian (hTall π), Matrix.one_mulVec]
        _ ≤ mdpGreenOp P_c H π *ᵥ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j :=
          mdpGreenOp_mulVec_mono P_c H π hlap_le
    have hEq : VLim = VStar := by
      ext i; have : Nonempty ↥(rectPolicySet S) := (rectPolicySet_nonempty hSne).to_subtype
      have hb_inf : BddBelow (Set.range fun π : ↥(rectPolicySet S) ↦
          (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i) :=
        ⟨VLim i, by rintro _ ⟨π, rfl⟩; exact hVLim_le π.1 π.2 i⟩
      dsimp only [VStar]
      exact le_antisymm (le_ciInf fun π ↦ hVLim_le π.1 π.2 i)
        ((ciInf_le hb_inf ⟨πStar, hπStar_mem⟩).trans_eq (congrFun hVLim_πStar.symm i))
    rw [← hEq]
    refine ⟨⟨hfp, fun V hV ↦ ?_⟩, ⟨πStar, hπStar_mem, hVLim_πStar⟩, hiter,
      ⟨fun π hπ j ↦ ?_, fun V hV ↦ ?_⟩⟩
    · have hconst : Tendsto (fun n ↦ T^[n] V) atTop (𝓝 V) := by
        have hid : ∀ n : ℕ, T^[n] V = V := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', ih]; change T V = V; exact hV.symm
        simp_rw [hid]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hconst (hiter V)
    · rw [mdpLaplacian_mulVec, Pi.sub_apply, sub_le_iff_le_add]
      have hj := rectBellmanOp_le P_c r VLim hπ j
      have hfpj : VLim j = rectBellmanOp P_c r S VLim j := congrFun hfp j
      linarith
    · calc
        V = mdpGreenOp P_c H πStar *ᵥ (mdpLaplacian P_c H πStar *ᵥ V) := by
          rw [Matrix.mulVec_mulVec, mdpGreenOp_mul_mdpLaplacian (hTall πStar), Matrix.one_mulVec]
        _ ≤ mdpGreenOp P_c H πStar *ᵥ fun j ↦ ∑ u : U, (πStar j.1 u).toReal * r u j :=
          mdpGreenOp_mulVec_mono P_c H πStar (hV πStar hπStar_mem)
        _ = VLim := hVLim_πStar.symm
  · have hsub : Subsingleton (H → ℝ) := ⟨fun f g ↦ funext fun i ↦ False.elim (hH ⟨i⟩)⟩
    obtain ⟨π₀, hπ₀⟩ := rectPolicySet_nonempty (S := S) hSne
    refine ⟨⟨Subsingleton.elim _ _, fun V _ ↦ Subsingleton.elim _ _⟩,
      ⟨π₀, hπ₀, Subsingleton.elim _ _⟩,
      fun V₀ ↦ ?_, ⟨fun _ _ i ↦ False.elim (hH ⟨i⟩), fun V _ i ↦ False.elim (hH ⟨i⟩)⟩⟩
    simp_rw [Subsingleton.elim (fun n ↦ (rectBellmanOp P_c r S)^[n] V₀) (fun _ ↦ VStar)]
    exact tendsto_const_nhds

theorem rectBellmanOp_sSup_coord [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [DecidableEq X] [Nonempty U] {H : Set X} [Fintype H]
    (P_c : X → U → PMF X) (r : U → H → ℝ) {S : H → Set (PMF U)}
    (hSne : ∀ i : H, (S i).Nonempty)
    (hScl : ∀ i : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' S i))
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) (i : H) :
    (⨅ π : ↥(rectPolicySet S),
        (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i) =
      sSup {v : ℝ | ∃ V : H → ℝ, (∀ π ∈ rectPolicySet S,
        mdpLaplacian P_c H π *ᵥ V ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j) ∧ V i = v} := by
  have hspec := rectBellmanOp_spec P_c r hSne hScl hd
  dsimp only at hspec
  have hG := hspec.2.2.2
  have hex : (⨅ π : ↥(rectPolicySet S),
        (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i) ∈
      {v : ℝ | ∃ V : H → ℝ, (∀ π ∈ rectPolicySet S,
        mdpLaplacian P_c H π *ᵥ V ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j) ∧ V i = v} :=
    ⟨_, hG.1, rfl⟩
  refine (le_csSup ?_ hex).antisymm (csSup_le ⟨_, hex⟩ ?_)
  · exact ⟨_, fun v ⟨V, hV, hv⟩ ↦ hv ▸ hG.2 hV i⟩
  · rintro v ⟨V, hV, rfl⟩; exact hG.2 hV i

/-- The image of `PMF A` in `ℝ^A` under `p ↦ (p ·).toReal` is closed. -/
theorem isClosed_image_pmf_univ (A : Type*) [Finite A] :
    IsClosed ((fun p : PMF A ↦ fun a : A ↦ (p a).toReal) '' Set.univ) := by
  cases nonempty_fintype A
  have hrange : (fun p : PMF A ↦ fun a : A ↦ (p a).toReal) '' Set.univ =
      (⋂ a : A, {α : A → ℝ | 0 ≤ α a}) ∩ {α : A → ℝ | ∑ a : A, α a = 1} := by
    rw [Set.image_univ]
    have h1 : Set.range (fun p : PMF A ↦ fun a : A ↦ (p a).toReal) =
        Set.range (fun t : Convexity.StdSimplex ℝ A ↦ (t.weights : A → ℝ)) := by
      ext α; constructor
      · rintro ⟨p, rfl⟩; exact ⟨pmfEquivStdSimplex p, funext fun a ↦ by simp⟩
      · rintro ⟨t, rfl⟩; refine ⟨pmfEquivStdSimplex.symm t, funext fun a ↦ ?_⟩
        dsimp; rw [pmfEquivStdSimplex_symm_apply, ENNReal.toReal_ofReal (t.weights_nonneg a)]
    rw [h1, Convexity.StdSimplex.range_toFun_comp_weights]
  rw [hrange]
  exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Attainment of `rectBellmanOp` for `S = fun _ ↦ Set.univ` by a deterministic policy. -/
theorem exists_pure_policy_attain_rectBellmanOp_univ [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite X] [DecidableEq X] [Nonempty U] {H : Set X} [Fintype H]
    (P_c : X → U → PMF X) (r : U → H → ℝ)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) :
    ∃ d : X → U,
      (fun i : H ↦ ⨅ π : ↥(rectPolicySet (H := H) (fun _ ↦ Set.univ)),
        (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i) =
      mdpGreenOp P_c H (purePolicy d) *ᵥ
        fun j ↦ ∑ u : U, policyMatrix (purePolicy d) j.1 u * r u j := by
  classical
  cases nonempty_fintype X
  have hSne : ∀ _ : H, (Set.univ : Set (PMF U)).Nonempty := fun _ ↦ Set.univ_nonempty
  have hScl : ∀ _ : H, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' Set.univ) :=
    fun _ ↦ isClosed_image_pmf_univ U
  have hspec := rectBellmanOp_spec P_c r hSne hScl hd
  let VStar : H → ℝ := fun i ↦ ⨅ π : ↥(rectPolicySet (H := H) (fun _ ↦ Set.univ)),
    (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i
  have hfp : VStar = rectBellmanOp P_c r (fun _ ↦ Set.univ) VStar := hspec.1.1
  have hmin : ∀ i : H, ∃ uStar : U, ∀ u : U,
      r uStar i + ∑ j : H, (P_c i.1 uStar j.1).toReal * VStar j ≤
        r u i + ∑ j : H, (P_c i.1 u j.1).toReal * VStar j := fun i ↦ by
    obtain ⟨uStar, _, huStar⟩ := Finset.exists_min_image (Finset.univ : Finset U)
      (fun u ↦ r u i + ∑ j : H, (P_c i.1 u j.1).toReal * VStar j) Finset.univ_nonempty
    exact ⟨uStar, fun u ↦ huStar u (Finset.mem_univ u)⟩
  choose dH hdH using hmin
  let d : X → U := fun x ↦ if hx : x ∈ H then dH ⟨x, hx⟩ else Classical.arbitrary U
  have hTd : VStar = (fun j : H ↦ ∑ u : U, policyMatrix (purePolicy d) j.1 u * r u j) +
      mdpTabooMatrix P_c H (purePolicy d) *ᵥ VStar := by
    ext i
    have hle := (congrFun hfp i).symm ▸
      rectBellmanOp_le P_c r VStar (π := purePolicy d) (fun _ ↦ Set.mem_univ _) i
    have hge : ∑ u : U, (purePolicy d i.1 u).toReal * r u i +
        (mdpTabooMatrix P_c H (purePolicy d) *ᵥ VStar) i ≤ VStar i := by
      rw [congrFun hfp i, rectBellmanOp_eq_iInf_pmf P_c r hSne VStar i]
      have : Nonempty ↥(Set.univ : Set (PMF U)) := Set.Nonempty.to_subtype Set.univ_nonempty
      refine le_ciInf fun p ↦ ?_
      have h1 : r (dH i) i + ∑ j : H, (P_c i.1 (dH i) j.1).toReal * VStar j =
          ∑ u : U, (purePolicy d i.1 u).toReal *
            (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * VStar j) := by
        simp only [purePolicy_apply, PMF.pure_apply, d, i.2, ↓reduceDIte]
        rw [Finset.sum_eq_single (dH i) (fun u _ hu ↦ by simp [hu]) (by simp)]
        simp
      rw [rectEval_eq_local, ← h1]
      calc
        r (dH i) i + ∑ j : H, (P_c i.1 (dH i) j.1).toReal * VStar j
            = ∑ u : U, (p.1 u).toReal *
                (r (dH i) i + ∑ j : H, (P_c i.1 (dH i) j.1).toReal * VStar j) := by
              rw [← Finset.sum_mul]
              have hsum1 : ∑ u : U, (p.1 u).toReal = 1 := by
                simpa [policyMatrix_apply] using sum_policyMatrix_row (fun _ ↦ p.1) i.1
              rw [hsum1, one_mul]
        _ ≤ ∑ u : U, (p.1 u).toReal * (r u i + ∑ j : H, (P_c i.1 u j.1).toReal * VStar j) :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hdH i u) ENNReal.toReal_nonneg
    exact le_antisymm (by simpa [policyMatrix_apply] using hle)
      (by simpa [policyMatrix_apply] using hge)
  have hTall := (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd (purePolicy d)
  exact ⟨d, (eq_add_mdpTabooMatrix_mulVec_iff hTall).1 hTd⟩

end RectContraction

end LyapunovAndRectBellman

end Papers.arxiv_2109_03307
