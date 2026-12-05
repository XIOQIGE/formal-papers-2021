module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05041.Model

/-!
# Stochastic Block Model Measure and Joint Network-Risk Space

Formalizes the bipartite stochastic block model and joint probability space of Section 2
(``) of Rukuang Huang, *A Phase Transition Phenomenon for Ruin Probabilities in a
Network of Agents and Objects* (`arXiv:2104.05041`):

1. **Stochastic block model probability space**: `bernWeight`, `SBMOmega`, `sbmJointPMF`, and
   `sbmJointMeasure` on agent types `s`, object types `t`, and bipartite graphs `G`.
2. **Marginal edge & group-edge formulas**: `sbm_edge_prob` (`ℙ(i ∼ j) = ∑_{k,l} p_{kl} w_k v_l`)
   and `sbm_group_edge_prob` (`model_setting.tex`, lines 101–107).
3. **Conditional Bernoulli product structure on `C^Q`**: `typeConfigQ`, `condGroupEdgeProb`,
   `typeConfigQProb`, `sbm_prob_typeConfigQ_and_groupEdges`, and `sbm_prob_typeConfigQ`.
4. **Joint network-and-risk probability space**: `JointOmega`, `jointMeasure`, `summativeRuinEvent`,
   and `summativeRuinProb` (`Ψ^Q(u)`).

## Main declarations

* `Papers.arxiv_2104_05041.sbmJointMeasure`: canonical SBM probability measure on `(s, t, G)`.
* `Papers.arxiv_2104_05041.sbm_edge_prob`, `Papers.arxiv_2104_05041.sbm_group_edge_prob`:
  exact marginal probabilities `ℙ(i ∼ j)` and `ℙ(Q ∼ j)`.
* `Papers.arxiv_2104_05041.condGroupEdgeProb`, `Papers.arxiv_2104_05041.typeConfigQProb`,
  `Papers.arxiv_2104_05041.sbm_prob_typeConfigQ_and_groupEdges`: conditional Bernoulli product
  factorization given `C^Q = c`.
* `Papers.arxiv_2104_05041.jointMeasure`, `Papers.arxiv_2104_05041.summativeRuinEvent`,
  `Papers.arxiv_2104_05041.summativeRuinProb`: joint network-and-risk space and summative ruin
  probability `Ψ^Q(u)`.

## Source correspondence

* `model_setting.tex` (``): `Ψ^Q(u)` (line 76) and
  the SBM formulas for `ℙ(i ∼ j)` and `ℙ(Q ∼ j)` (lines 99–108).
* `explain_phase_transition.tex`: type configurations `C^Q` and
  conditional edge probabilities `p(c_j)` (lines 37–43).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2104_05041

/-! ### 1. Stochastic Block Model Probability Space -/

/-- Bernoulli point-mass weight `p` if `b = true` and `1 - p` if `b = false`. -/
def bernWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

theorem bernWeight_def (p : ℝ) (b : Bool) :
    bernWeight p b = if b then p else 1 - p := rfl

theorem bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWeight p b := by
  unfold bernWeight; split_ifs <;> linarith

@[simp]
theorem bernWeight_true_add_false (p : ℝ) :
    bernWeight p true + bernWeight p false = 1 := by
  simp [bernWeight]

theorem sum_bool_bernWeight (p : ℝ) :
    ∑ b : Bool, bernWeight p b = 1 := by
  simp [bernWeight]

/-- Joint type-and-graph state space `(s, t, G)` of the bipartite stochastic block model. -/
abbrev SBMOmega (params : RiskParams) :=
  (Fin params.q → Fin params.K) × (Fin params.d → Fin params.L) ×
    (Fin params.q → Fin params.d → Bool)

/-- Joint probability mass function `ℙ(S = s, T = t, G = g)` of the stochastic block model. -/
def sbmJointPMF (params : RiskParams) (ω : SBMOmega params) : ℝ :=
  (∏ i : Fin params.q, params.w (ω.1 i)) *
    (∏ j : Fin params.d, params.v (ω.2.1 j)) *
    (∏ i : Fin params.q, ∏ j : Fin params.d, bernWeight (params.p (ω.1 i) (ω.2.1 j)) (ω.2.2 i j))

theorem sbmJointPMF_def (params : RiskParams) (ω : SBMOmega params) :
    sbmJointPMF params ω =
      (∏ i : Fin params.q, params.w (ω.1 i)) *
        (∏ j : Fin params.d, params.v (ω.2.1 j)) *
        (∏ i : Fin params.q, ∏ j : Fin params.d,
          bernWeight (params.p (ω.1 i) (ω.2.1 j)) (ω.2.2 i j)) := rfl

theorem sbmJointPMF_nonneg (params : RiskParams) (ω : SBMOmega params) :
    0 ≤ sbmJointPMF params ω := by
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Finset.prod_nonneg fun i _ ↦ params.hw_nonneg (ω.1 i)
  · exact Finset.prod_nonneg fun j _ ↦ params.hv_nonneg (ω.2.1 j)
  · exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
      bernWeight_nonneg (params.hp_nonneg _ _) (params.hp_le_one _ _) _

private lemma sum_graph_prod_bernWeight (params : RiskParams)
    (s : Fin params.q → Fin params.K) (t : Fin params.d → Fin params.L) :
    ∑ g : Fin params.q → Fin params.d → Bool,
      (∏ i : Fin params.q, ∏ j : Fin params.d, bernWeight (params.p (s i) (t j)) (g i j)) = 1 := by
  have hprod_equiv :
      (∑ g : Fin params.q → Fin params.d → Bool,
        ∏ i : Fin params.q, ∏ j : Fin params.d, bernWeight (params.p (s i) (t j)) (g i j)) =
      ∑ g' : (Fin params.q × Fin params.d) → Bool,
        ∏ ij : Fin params.q × Fin params.d, bernWeight (params.p (s ij.1) (t ij.2)) (g' ij) := by
    refine Fintype.sum_equiv (Equiv.curry (Fin params.q) (Fin params.d) Bool).symm _ _ fun g ↦ ?_
    rw [Fintype.prod_prod_type]
    rfl
  rw [hprod_equiv, ← Fintype.prod_sum]
  simp

theorem sum_sbmJointPMF (params : RiskParams) :
    ∑ ω : SBMOmega params, sbmJointPMF params ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sbmJointPMF, ← Finset.mul_sum, sum_graph_prod_bernWeight,
    mul_one, ← Finset.mul_sum]
  have hv_prod : ∑ t : Fin params.d → Fin params.L, ∏ j : Fin params.d, params.v (t j) = 1 := by
    rw [← Fintype.prod_sum]
    simp [params.hv_sum]
  have hw_prod : ∑ s : Fin params.q → Fin params.K, ∏ i : Fin params.q, params.w (s i) = 1 := by
    rw [← Fintype.prod_sum]
    simp [params.hw_sum]
  simp [hv_prod, hw_prod]

/-- Canonical finite-support probability measure on `SBMOmega params`. -/
def sbmJointMeasure (params : RiskParams) : Measure (SBMOmega params) :=
  Measure.sum fun ω : SBMOmega params ↦ ENNReal.ofReal (sbmJointPMF params ω) • Measure.dirac ω

instance isProbabilityMeasure_sbmJointMeasure (params : RiskParams) :
    IsProbabilityMeasure (sbmJointMeasure params) := by
  constructor
  rw [sbmJointMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem,
    Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ sbmJointPMF_nonneg params ω),
    sum_sbmJointPMF, ENNReal.ofReal_one]

theorem sbmJointMeasure_real_apply (params : RiskParams) (A : Set (SBMOmega params)) :
    (sbmJointMeasure params).real A =
      ∑ ω : SBMOmega params, A.indicator (sbmJointPMF params) ω := by
  rw [measureReal_def, sbmJointMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    smul_eq_mul, tsum_fintype]
  rw [ENNReal.toReal_sum (fun ω _ ↦ by by_cases hω : ω ∈ A <;> simp [hω])]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · simp [hω, ENNReal.toReal_ofReal (sbmJointPMF_nonneg params ω)]
  · simp [hω]

/-! ### 2. Marginal Edge Probabilities and Conditional Bernoulli Factorization -/

/-- Single-edge probability in the stochastic block model (`model_setting.tex`, line 101):
`ℙ(i ∼ j) = ∑_{k=1}^K ∑_{l=1}^L p_{kl} w_k v_l`. -/
theorem sbm_edge_prob (params : RiskParams) (i : Fin params.q) (j : Fin params.d) :
    (sbmJointMeasure params).real {ω : SBMOmega params | ω.2.2 i j = true} =
      ∑ k : Fin params.K, ∑ l : Fin params.L, params.p k l * params.w k * params.v l := by
  rw [sbmJointMeasure_real_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_ofPred_eq]
  have hinner (s : Fin params.q → Fin params.K) (t : Fin params.d → Fin params.L) :
      (∑ g : Fin params.q → Fin params.d → Bool,
        if g i j = true then sbmJointPMF params (s, t, g) else 0) =
      (∏ i' : Fin params.q, params.w (s i')) * (∏ j' : Fin params.d, params.v (t j')) *
        params.p (s i) (t j) := by
    have hprod_equiv :
        (∑ g : Fin params.q → Fin params.d → Bool,
          if g i j = true then
            ∏ i' : Fin params.q, ∏ j' : Fin params.d, bernWeight (params.p (s i') (t j')) (g i' j')
          else 0) =
        ∑ g' : (Fin params.q × Fin params.d) → Bool,
          ∏ ij : Fin params.q × Fin params.d,
            if ij = (i, j) then
              (if g' ij = true then params.p (s i) (t j) else 0)
            else bernWeight (params.p (s ij.1) (t ij.2)) (g' ij) := by
      refine Fintype.sum_equiv (Equiv.curry (Fin params.q) (Fin params.d) Bool).symm _ _ fun g ↦ ?_
      by_cases hg : g i j = true
      · simp only [hg, ↓reduceIte, Equiv.curry_symm_apply]
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i' _ ↦ Finset.prod_congr rfl fun j' _ ↦ ?_
        by_cases hij : (i', j') = (i, j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
          simp [bernWeight, hg]
        · simp [hij]
      · simp only [hg, Equiv.curry_symm_apply]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ (i, j)) (by simp [hg])
    have hfactor :
        (∑ g' : (Fin params.q × Fin params.d) → Bool,
          ∏ ij : Fin params.q × Fin params.d,
            if ij = (i, j) then
              (if g' ij = true then params.p (s i) (t j) else 0)
            else bernWeight (params.p (s ij.1) (t ij.2)) (g' ij)) =
        params.p (s i) (t j) := by
      rw [← Fintype.prod_sum (f := fun (ij : Fin params.q × Fin params.d) (bit : Bool) ↦
        if ij = (i, j) then (if bit = true then params.p (s i) (t j) else 0)
        else bernWeight (params.p (s ij.1) (t ij.2)) bit), Finset.prod_eq_single (i, j)]
      · simp
      · intro ij _ hij
        simp [hij]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [sbmJointPMF, ← mul_ite_zero, ← Finset.mul_sum]
    rw [hprod_equiv, hfactor]
  simp_rw [hinner]
  have hw_eval (k : Fin params.K) :
      (∑ s : Fin params.q → Fin params.K,
        if s i = k then ∏ i' : Fin params.q, params.w (s i') else 0) = params.w k := by
    have hrewrite :
        (∑ s : Fin params.q → Fin params.K,
          if s i = k then ∏ i' : Fin params.q, params.w (s i') else 0) =
        ∑ s : Fin params.q → Fin params.K,
          ∏ i' : Fin params.q, if i' = i then (if s i' = k then params.w k else 0)
            else params.w (s i') := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s i = k
      · simp only [hs, ↓reduceIte]
        refine Finset.prod_congr rfl fun i' _ ↦ ?_
        by_cases hi' : i' = i
        · subst hi'; simp [hs]
        · simp [hi']
      · simp only [hs, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hs])
    rw [hrewrite, ← Fintype.prod_sum (f := fun (i' : Fin params.q) (k' : Fin params.K) ↦
      if i' = i then (if k' = k then params.w k else 0) else params.w k'),
      Finset.prod_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi', params.hw_sum]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hv_eval (l : Fin params.L) :
      (∑ t : Fin params.d → Fin params.L,
        if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) = params.v l := by
    have hrewrite :
        (∑ t : Fin params.d → Fin params.L,
          if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) =
        ∑ t : Fin params.d → Fin params.L,
          ∏ j' : Fin params.d, if j' = j then (if t j' = l then params.v l else 0)
            else params.v (t j') := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t j = l
      · simp only [ht, ↓reduceIte]
        refine Finset.prod_congr rfl fun j' _ ↦ ?_
        by_cases hj' : j' = j
        · subst hj'; simp [ht]
        · simp [hj']
      · simp only [ht, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ht])
    rw [hrewrite, ← Fintype.prod_sum (f := fun (j' : Fin params.d) (l' : Fin params.L) ↦
      if j' = j then (if l' = l then params.v l else 0) else params.v l'),
      Finset.prod_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj', params.hv_sum]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsplit :
      (∑ s : Fin params.q → Fin params.K, ∑ t : Fin params.d → Fin params.L,
        (∏ i' : Fin params.q, params.w (s i')) * (∏ j' : Fin params.d, params.v (t j')) *
          params.p (s i) (t j)) =
      ∑ k : Fin params.K, ∑ l : Fin params.L,
        (∑ s : Fin params.q → Fin params.K,
          if s i = k then ∏ i' : Fin params.q, params.w (s i') else 0) *
        (∑ t : Fin params.d → Fin params.L,
          if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) *
        params.p k l := by
    symm
    calc ∑ k : Fin params.K, ∑ l : Fin params.L,
          (∑ s : Fin params.q → Fin params.K,
            if s i = k then ∏ i' : Fin params.q, params.w (s i') else 0) *
          (∑ t : Fin params.d → Fin params.L,
            if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) *
          params.p k l
        = ∑ s : Fin params.q → Fin params.K, ∑ t : Fin params.d → Fin params.L,
            ∑ k : Fin params.K, ∑ l : Fin params.L,
              (if s i = k then ∏ i' : Fin params.q, params.w (s i') else 0) *
              (if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) *
              params.p k l := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, l]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
          conv_lhs => enter [2, s, 2, l]; rw [Finset.sum_comm]
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          conv_lhs => enter [2, s, 2, t]; rw [Finset.sum_comm]
      _ = ∑ s : Fin params.q → Fin params.K, ∑ t : Fin params.d → Fin params.L,
            ((∏ i' : Fin params.q, params.w (s i')) * (∏ j' : Fin params.d, params.v (t j')) *
              params.p (s i) (t j)) := by
          refine Finset.sum_congr (M := ℝ) rfl fun s _ ↦
            Finset.sum_congr (M := ℝ) rfl fun t _ ↦ ?_
          simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            reduceIte]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hw_eval k, hv_eval l]
  ring

/-- Type configuration `C^Q = ({s(i)}_{i ∈ Q}, {t(j)}_{j=1}^d)` on `Q` and all objects
(`explain_phase_transition.tex`, line 38). -/
def typeConfigQ {params : RiskParams} (Q : Finset (Fin params.q)) (ω : SBMOmega params) :
    (Q → Fin params.K) × (Fin params.d → Fin params.L) :=
  (fun i ↦ ω.1 i.1, ω.2.1)

/-- Conditional edge probability `p(c_j) = ℙ(Q ∼ j | C^Q_j = c_j)`
(`explain_phase_transition.tex`, line 42). -/
def condGroupEdgeProb (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) : ℝ :=
  1 - ∏ i : Q, (1 - params.p (c.1 i) (c.2 j))

theorem condGroupEdgeProb_def (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) :
    condGroupEdgeProb params Q c j = 1 - ∏ i : Q, (1 - params.p (c.1 i) (c.2 j)) := rfl

theorem condGroupEdgeProb_nonneg (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) :
    0 ≤ condGroupEdgeProb params Q c j := by
  unfold condGroupEdgeProb
  have hle : (∏ i : Q, (1 - params.p (c.1 i) (c.2 j))) ≤ 1 := by
    induction Finset.univ (α := Q) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      calc (1 - params.p (c.1 a) (c.2 j)) * ∏ i ∈ s, (1 - params.p (c.1 i) (c.2 j))
          ≤ 1 * 1 := mul_le_mul (sub_le_self _ (params.hp_nonneg _ _)) ih
            (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (params.hp_le_one _ _)) zero_le_one
        _ = 1 := one_mul 1
  linarith

theorem condGroupEdgeProb_le_one (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (j : Fin params.d) :
    condGroupEdgeProb params Q c j ≤ 1 := by
  unfold condGroupEdgeProb
  have hnn : 0 ≤ ∏ i : Q, (1 - params.p (c.1 i) (c.2 j)) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (params.hp_le_one _ _)
  linarith

/-- Probability mass of a type configuration `c = (s_Q, t)` under the SBM:
`ℙ(C^Q = c) = (∏_{i ∈ Q} w_{s_Q(i)}) (∏_{j=1}^d v_{t(j)})`. -/
def typeConfigQProb (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) : ℝ :=
  (∏ i : Q, params.w (c.1 i)) * (∏ j : Fin params.d, params.v (c.2 j))

theorem typeConfigQProb_nonneg (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
    0 ≤ typeConfigQProb params Q c :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ params.hw_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ params.hv_nonneg _)

theorem sum_typeConfigQProb (params : RiskParams) (Q : Finset (Fin params.q)) :
    ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L), typeConfigQProb params Q c = 1 := by
  rw [Fintype.sum_prod_type]
  have hv : ∑ t : Fin params.d → Fin params.L, ∏ j : Fin params.d, params.v (t j) = 1 := by
    rw [← Fintype.prod_sum]; simp [params.hv_sum]
  have hw : ∑ sQ : Q → Fin params.K, ∏ i : Q, params.w (sQ i) = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : Q) (k : Fin params.K) ↦ params.w k)]
    simp [params.hw_sum]
  simp_rw [typeConfigQProb, ← Finset.mul_sum, hv, mul_one, hw]

private lemma sum_full_agents_restrict_eq (params : RiskParams) (Q : Finset (Fin params.q))
    (sQ : Q → Fin params.K) :
    (∑ s : Fin params.q → Fin params.K,
      if (fun i : Q ↦ s i.1) = sQ then ∏ i : Fin params.q, params.w (s i) else 0) =
    ∏ i : Q, params.w (sQ i) := by
  have hrewrite :
      (∑ s : Fin params.q → Fin params.K,
        if (fun i : Q ↦ s i.1) = sQ then ∏ i : Fin params.q, params.w (s i) else 0) =
      ∑ s : Fin params.q → Fin params.K,
        ∏ i : Fin params.q,
          if hi : i ∈ Q then (if s i = sQ ⟨i, hi⟩ then params.w (sQ ⟨i, hi⟩) else 0)
          else params.w (s i) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : (fun i : Q ↦ s i.1) = sQ
    · simp only [hs, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ Q
      · have hval : s i = sQ ⟨i, hi⟩ := congr_fun hs ⟨i, hi⟩
        simp [hi, hval]
      · simp [hi]
    · simp only [hs, ↓reduceIte]
      have hex : ∃ i : Q, s i.1 ≠ sQ i := by
        by_contra hall; push Not at hall; exact hs (funext hall)
      obtain ⟨⟨i₀, hi₀⟩, hne⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne])
  let g : Fin params.q → ℝ := fun i ↦ ∑ k : Fin params.K,
    if hi : i ∈ Q then (if k = sQ ⟨i, hi⟩ then params.w (sQ ⟨i, hi⟩) else 0) else params.w k
  have hprod_sum :
      (∑ s : Fin params.q → Fin params.K,
        ∏ i : Fin params.q,
          if hi : i ∈ Q then (if s i = sQ ⟨i, hi⟩ then params.w (sQ ⟨i, hi⟩) else 0)
          else params.w (s i)) =
      ∏ i : Fin params.q, g i :=
    (Fintype.prod_sum (fun (i : Fin params.q) (k : Fin params.K) ↦
      if hi : i ∈ Q then (if k = sQ ⟨i, hi⟩ then params.w (sQ ⟨i, hi⟩) else 0)
      else params.w k)).symm
  have hsplit := Finset.prod_mul_prod_compl Q g
  have hcompl : ∏ i ∈ Qᶜ, g i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hiQ : i ∉ Q := Finset.mem_compl.mp hi
    simp [g, hiQ, params.hw_sum]
  rw [hrewrite, hprod_sum, ← hsplit, hcompl, mul_one, ← Finset.prod_coe_sort Q]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [g, i.2]

private lemma sum_column_groupEdgeInd_eq (params : RiskParams) (Q : Finset (Fin params.q))
    (s : Fin params.q → Fin params.K) (l : Fin params.L) (b : Bool) :
    (∑ col : Fin params.q → Bool,
      if (∃ i ∈ Q, col i = true) ↔ b = true then
        ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)
      else 0) =
    bernWeight (1 - ∏ i : Q, (1 - params.p (s i.1) l)) b := by
  have hfalse :
      (∑ col : Fin params.q → Bool,
        if (∃ i ∈ Q, col i = true) ↔ false = true then
          ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)
        else 0) =
      ∏ i : Q, (1 - params.p (s i.1) l) := by
    have hrewrite :
        (∑ col : Fin params.q → Bool,
          if (∃ i ∈ Q, col i = true) ↔ false = true then
            ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)
          else 0) =
        ∑ col : Fin params.q → Bool,
          ∏ i : Fin params.q,
            if i ∈ Q then (if col i = false then 1 - params.p (s i) l else 0)
            else bernWeight (params.p (s i) l) (col i) := by
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      by_cases hcol : ∀ i ∈ Q, col i = false
      · have hcond : ((∃ i ∈ Q, col i = true) ↔ false = true) := by
          simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
          intro i hi; simp [hcol i hi]
        simp only [hcond, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ Q
        · simp [hi, hcol i hi, bernWeight]
        · simp [hi]
      · have hcond : ¬((∃ i ∈ Q, col i = true) ↔ false = true) := by
          simp only [Bool.false_eq_true, iff_false, not_exists, not_and, Bool.not_eq_true]
          exact hcol
        simp only [hcond, ↓reduceIte]
        push Not at hcol
        obtain ⟨i₀, hi₀, hne⟩ := hcol
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne])
    let g : Fin params.q → ℝ := fun i ↦ ∑ bit : Bool,
      if i ∈ Q then (if bit = false then 1 - params.p (s i) l else 0)
      else bernWeight (params.p (s i) l) bit
    have hprod_sum :
        (∑ col : Fin params.q → Bool,
          ∏ i : Fin params.q,
            if i ∈ Q then (if col i = false then 1 - params.p (s i) l else 0)
            else bernWeight (params.p (s i) l) (col i)) =
        ∏ i : Fin params.q, g i :=
      (Fintype.prod_sum (fun (i : Fin params.q) (bit : Bool) ↦
        if i ∈ Q then (if bit = false then 1 - params.p (s i) l else 0)
        else bernWeight (params.p (s i) l) bit)).symm
    have hsplit := Finset.prod_mul_prod_compl Q g
    have hcompl : ∏ i ∈ Qᶜ, g i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hiQ : i ∉ Q := Finset.mem_compl.mp hi
      simp [g, hiQ]
    rw [hrewrite, hprod_sum, ← hsplit, hcompl, mul_one, ← Finset.prod_coe_sort Q]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [g, i.2]
  cases b
  · simpa [bernWeight] using hfalse
  · have htot :
        (∑ col : Fin params.q → Bool,
          ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)) = 1 := by
      rw [← Fintype.prod_sum]; simp
    have hsum_split :
        (∑ col : Fin params.q → Bool,
          if (∃ i ∈ Q, col i = true) ↔ true = true then
            ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)
          else 0) +
        (∑ col : Fin params.q → Bool,
          if (∃ i ∈ Q, col i = true) ↔ false = true then
            ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)
          else 0) =
        ∑ col : Fin params.q → Bool,
          ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      by_cases h : ∃ i ∈ Q, col i = true <;> simp [h]
    have htrue_val :
        (∑ col : Fin params.q → Bool,
          if (∃ i ∈ Q, col i = true) ↔ true = true then
            ∏ i : Fin params.q, bernWeight (params.p (s i) l) (col i)
          else 0) =
        1 - ∏ i : Q, (1 - params.p (s i.1) l) := by
      linarith
    simpa [bernWeight] using htrue_val

/-- Exact joint probability of `C^Q = c` and the group-edge pattern `b : Fin d → Bool`:
`ℙ(C^Q = c ∧ ∀ j, (Q ∼ j) = b_j) = ℙ(C^Q = c) ∏_{j=1}^d bernWeight(p(c_j), b_j)`.
This simultaneously establishes the marginal distribution of `C^Q`, the conditional probabilities
`p(c_j)`, and the conditional independence of `I_1, …, I_d` given `C^Q = c`. -/
theorem sbm_prob_typeConfigQ_and_groupEdges (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) (b : Fin params.d → Bool) :
    (sbmJointMeasure params).real
        {ω : SBMOmega params |
          typeConfigQ Q ω = c ∧ ∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true} =
      typeConfigQProb params Q c *
        ∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q c j) (b j) := by
  rw [sbmJointMeasure_real_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_ofPred_eq]
  have hgraph (s : Fin params.q → Fin params.K) (t : Fin params.d → Fin params.L)
      (hs : (fun i : Q ↦ s i.1) = c.1) :
      (∑ g : Fin params.q → Fin params.d → Bool,
        if ∀ j, (∃ i ∈ Q, g i j = true) ↔ b j = true then
          ∏ i : Fin params.q, ∏ j : Fin params.d, bernWeight (params.p (s i) (t j)) (g i j)
        else 0) =
      ∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q (c.1, t) j) (b j) := by
    have hswap :
        (∑ g : Fin params.q → Fin params.d → Bool,
          if ∀ j, (∃ i ∈ Q, g i j = true) ↔ b j = true then
            ∏ i : Fin params.q, ∏ j : Fin params.d, bernWeight (params.p (s i) (t j)) (g i j)
          else 0) =
        ∑ cols : Fin params.d → Fin params.q → Bool,
          ∏ j : Fin params.d,
            if (∃ i ∈ Q, cols j i = true) ↔ b j = true then
              ∏ i : Fin params.q, bernWeight (params.p (s i) (t j)) (cols j i)
            else 0 := by
      refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Bool) _ _ fun g ↦ ?_
      by_cases hg : ∀ j, (∃ i ∈ Q, g i j = true) ↔ b j = true
      · simp only [hg, forall_const, reduceIte, Equiv.piComm_apply]
        rw [Finset.prod_comm]
      · simp only [hg, reduceIte, Equiv.piComm_apply]
        have hex : ∃ j₀, ¬((∃ i ∈ Q, g i j₀ = true) ↔ b j₀ = true) := by
          by_contra hall; push Not at hall; exact hg hall
        obtain ⟨j₀, hj₀⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hj₀' : ¬((∃ i ∈ Q, Function.swap g j₀ i = true) ↔ b j₀ = true) := hj₀
        simp only [hj₀', reduceIte]
    rw [hswap, ← Fintype.prod_sum (f := fun (j : Fin params.d) (col : Fin params.q → Bool) ↦
      if (∃ i ∈ Q, col i = true) ↔ b j = true then
        ∏ i : Fin params.q, bernWeight (params.p (s i) (t j)) (col i)
      else 0)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sum_column_groupEdgeInd_eq params Q s (t j) (b j)]
    congr 2
    dsimp only [condGroupEdgeProb]
    congr 1
    ext i
    have hsi : s i.1 = c.1 i := congr_fun hs i
    simp [hsi]
  have houter :
      (∑ s : Fin params.q → Fin params.K, ∑ t : Fin params.d → Fin params.L,
        ∑ g : Fin params.q → Fin params.d → Bool,
          if typeConfigQ Q (s, t, g) = c ∧ ∀ j, (∃ i ∈ Q, g i j = true) ↔ b j = true then
            sbmJointPMF params (s, t, g)
          else 0) =
      (∑ s : Fin params.q → Fin params.K,
        if (fun i : Q ↦ s i.1) = c.1 then ∏ i : Fin params.q, params.w (s i) else 0) *
      (∏ j : Fin params.d, params.v (c.2 j)) *
      (∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q c j) (b j)) := by
    have hterm (s : Fin params.q → Fin params.K) (t : Fin params.d → Fin params.L) :
        (∑ g : Fin params.q → Fin params.d → Bool,
          if typeConfigQ Q (s, t, g) = c ∧ ∀ j, (∃ i ∈ Q, g i j = true) ↔ b j = true then
            sbmJointPMF params (s, t, g)
          else 0) =
        if (fun i : Q ↦ s i.1) = c.1 ∧ t = c.2 then
          (∏ i : Fin params.q, params.w (s i)) * (∏ j : Fin params.d, params.v (c.2 j)) *
            (∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q c j) (b j))
        else 0 := by
      by_cases hst : (fun i : Q ↦ s i.1) = c.1 ∧ t = c.2
      · have hst' : ∀ g : Fin params.q → Fin params.d → Bool, typeConfigQ Q (s, c.2, g) = c :=
          fun _ ↦ by rw [← Prod.mk.eta (p := c)]; simp [typeConfigQ, hst.1]
        simp only [hst, hst', true_and, reduceIte, sbmJointPMF, ← mul_ite_zero, ← Finset.mul_sum]
        rw [hgraph s c.2 hst.1]
      · have hst' : ∀ g : Fin params.q → Fin params.d → Bool, ¬typeConfigQ Q (s, t, g) = c :=
          fun _ h ↦ by
            apply hst; rw [← Prod.mk.eta (p := c)] at h
            simp only [typeConfigQ, Prod.mk.injEq] at h; exact h
        simp only [hst, hst', false_and, reduceIte, Finset.sum_const_zero]
    simp_rw [hterm]
    have ht_sum (s : Fin params.q → Fin params.K) :
        (∑ t : Fin params.d → Fin params.L,
          if (fun i : Q ↦ s i.1) = c.1 ∧ t = c.2 then
            (∏ i : Fin params.q, params.w (s i)) * (∏ j : Fin params.d, params.v (c.2 j)) *
              (∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q c j) (b j))
          else 0) =
        if (fun i : Q ↦ s i.1) = c.1 then
          (∏ i : Fin params.q, params.w (s i)) * (∏ j : Fin params.d, params.v (c.2 j)) *
            (∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q c j) (b j))
        else 0 := by
      by_cases hs : (fun i : Q ↦ s i.1) = c.1
      · simp only [hs, true_and, reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [hs, false_and, reduceIte, Finset.sum_const_zero]
    simp_rw [ht_sum]
    symm
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [houter, sum_full_agents_restrict_eq params Q c.1, typeConfigQProb]

/-- Marginal probability `ℙ(C^Q = c) = typeConfigQProb params Q c`. -/
theorem sbm_prob_typeConfigQ (params : RiskParams) (Q : Finset (Fin params.q))
    (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
    (sbmJointMeasure params).real {ω : SBMOmega params | typeConfigQ Q ω = c} =
      typeConfigQProb params Q c := by
  have hpart :
      (sbmJointMeasure params).real {ω : SBMOmega params | typeConfigQ Q ω = c} =
      ∑ b : Fin params.d → Bool,
        (sbmJointMeasure params).real
          {ω : SBMOmega params |
            typeConfigQ Q ω = c ∧ ∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true} := by
    simp_rw [sbmJointMeasure_real_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hc : typeConfigQ Q ω = c
    · simp only [hc, true_and, reduceIte]
      rw [Finset.sum_eq_single (fun j ↦ decide (∃ i ∈ Q, ω.2.2 i j = true))]
      · simp
      · intro b _ hb
        have hnot : ¬(∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true) := by
          intro hall; apply hb; ext j; simp [hall j]
        simp [hnot]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hc]
  rw [hpart]
  simp_rw [sbm_prob_typeConfigQ_and_groupEdges, ← Finset.mul_sum, ← Fintype.prod_sum,
    sum_bool_bernWeight, Finset.prod_const_one, mul_one]

/-- Marginal probability of any predicate on the type configuration `C^Q`:
`ℙ(P(C^Q)) = ∑_c (if P c then ℙ(C^Q = c) else 0)`. -/
theorem sbm_prob_typeConfigQ_pred (params : RiskParams) (Q : Finset (Fin params.q))
    (P : ((Q → Fin params.K) × (Fin params.d → Fin params.L)) → Prop) [DecidablePred P] :
    (sbmJointMeasure params).real {ω : SBMOmega params | P (typeConfigQ Q ω)} =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        if P c then typeConfigQProb params Q c else 0 := by
  simp_rw [← sbm_prob_typeConfigQ params Q, sbmJointMeasure_real_apply, Set.indicator_apply,
    Set.mem_ofPred_eq]
  have hpush : ∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      (if P c then ∑ ω : SBMOmega params, if typeConfigQ Q ω = c then sbmJointPMF params ω else 0
        else 0) =
      ∑ ω : SBMOmega params,
        if P c ∧ typeConfigQ Q ω = c then sbmJointPMF params ω else 0 := by
    intro c; split_ifs with hP <;> simp [hP]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (typeConfigQ Q ω)]
  · simp
  · intro c _ hc; simp [hc.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Marginal group-edge probability in the stochastic block model (`model_setting.tex`, line 107):
`ℙ(Q ∼ j) = ∑_{k_1=1}^K ⋯ ∑_{k_{|Q|}=1}^K ∑_{l=1}^L (1 - ∏_{i ∈ Q} (1 - p_{k_i l})) v_l w_{k_1} ⋯`
`w_{k_{|Q|}}`. -/
theorem sbm_group_edge_prob (params : RiskParams) (Q : Finset (Fin params.q)) (j : Fin params.d) :
    (sbmJointMeasure params).real {ω : SBMOmega params | ∃ i ∈ Q, ω.2.2 i j = true} =
      ∑ sQ : Q → Fin params.K, ∑ l : Fin params.L,
        (1 - ∏ i : Q, (1 - params.p (sQ i) l)) * params.v l * ∏ i : Q, params.w (sQ i) := by
  have hpart :
      (sbmJointMeasure params).real {ω : SBMOmega params | ∃ i ∈ Q, ω.2.2 i j = true} =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        ∑ b : Fin params.d → Bool,
          if b j = true then
            (sbmJointMeasure params).real
              {ω : SBMOmega params |
                typeConfigQ Q ω = c ∧ ∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true}
          else 0 := by
    simp_rw [sbmJointMeasure_real_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    symm
    calc (∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          ∑ b : Fin params.d → Bool,
            if b j = true then
              ∑ ω : SBMOmega params,
                if typeConfigQ Q ω = c ∧ (∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true) then
                  sbmJointPMF params ω
                else 0
            else 0 : ℝ)
        = ∑ ω : SBMOmega params, ∑ b : Fin params.d → Bool,
            ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
              if b j = true then
                if typeConfigQ Q ω = c ∧ (∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true) then
                  sbmJointPMF params ω
                else 0
              else 0 := by
          have hpush (c : (Q → Fin params.K) × (Fin params.d → Fin params.L))
              (b : Fin params.d → Bool) :
              (if b j = true then
                ∑ ω : SBMOmega params,
                  if typeConfigQ Q ω = c ∧ (∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true) then
                    sbmJointPMF params ω
                  else 0
              else 0) =
              ∑ ω : SBMOmega params,
                if b j = true then
                  if typeConfigQ Q ω = c ∧ (∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true) then
                    sbmJointPMF params ω
                  else 0
                else 0 := by
            by_cases hbj : b j = true <;> simp [hbj]
          simp_rw [hpush]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, b]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ ω : SBMOmega params, if ∃ i ∈ Q, ω.2.2 i j = true then sbmJointPMF params ω else 0 := by
          refine Finset.sum_congr (M := ℝ) rfl fun ω _ ↦ ?_
          have hb_sum (b : Fin params.d → Bool) :
              (∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
                if b j = true then
                  if typeConfigQ Q ω = c ∧
                      ∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true then
                    sbmJointPMF params ω
                  else 0
                else 0) =
              if b j = true ∧ ∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true then
                sbmJointPMF params ω
              else 0 := by
            rw [Finset.sum_eq_single (typeConfigQ Q ω)]
            · by_cases hbj : b j = true <;>
                by_cases hall : ∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true <;>
                simp [hbj, hall]
            · intro c _ hc
              split_ifs with h1 h2
              · exact absurd h2.1.symm hc
              · rfl
              · rfl
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp_rw [hb_sum]
          rw [Finset.sum_eq_single (fun j' ↦ decide (∃ i ∈ Q, ω.2.2 i j' = true))]
          · by_cases h : ∃ i ∈ Q, ω.2.2 i j = true <;> simp [h]
          · intro b _ hb
            have hnot : ¬(∀ j', (∃ i ∈ Q, ω.2.2 i j' = true) ↔ b j' = true) := by
              intro hall; apply hb; ext j'; simp [hall j']
            simp [hnot]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hpart, Fintype.sum_prod_type]
  simp_rw [sbm_prob_typeConfigQ_and_groupEdges, ← mul_ite_zero]
  have hsum_b (c : (Q → Fin params.K) × (Fin params.d → Fin params.L)) :
      (∑ b : Fin params.d → Bool,
        typeConfigQProb params Q c *
          if b j = true then
            ∏ j' : Fin params.d, bernWeight (condGroupEdgeProb params Q c j') (b j')
          else 0) =
      typeConfigQProb params Q c * condGroupEdgeProb params Q c j := by
    rw [← Finset.mul_sum]
    congr 1
    have hrewrite :
        (∑ b : Fin params.d → Bool,
          if b j = true then
            ∏ j' : Fin params.d, bernWeight (condGroupEdgeProb params Q c j') (b j')
          else 0) =
        ∑ b : Fin params.d → Bool,
          ∏ j' : Fin params.d,
            (if j' = j then (if b j' = true then condGroupEdgeProb params Q c j else 0)
             else bernWeight (condGroupEdgeProb params Q c j') (b j') : ℝ) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbj : b j = true
      · simp only [hbj, reduceIte]
        refine Finset.prod_congr rfl fun j' _ ↦ ?_
        by_cases hj' : j' = j
        · subst hj'; simp [bernWeight, hbj]
        · simp [hj']
      · simp only [hbj]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hbj])
    rw [hrewrite, ← Fintype.prod_sum (f := fun (j' : Fin params.d) (bit : Bool) ↦
      if j' = j then (if bit = true then condGroupEdgeProb params Q c j else 0)
      else bernWeight (condGroupEdgeProb params Q c j') bit), Finset.prod_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum_b, typeConfigQProb, condGroupEdgeProb]
  refine Finset.sum_congr rfl fun sQ _ ↦ ?_
  have ht_eval (l : Fin params.L) :
      (∑ t : Fin params.d → Fin params.L,
        if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) = params.v l := by
    have hrewrite :
        (∑ t : Fin params.d → Fin params.L,
          if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) =
        ∑ t : Fin params.d → Fin params.L,
          ∏ j' : Fin params.d,
            if j' = j then (if t j' = l then params.v l else 0) else params.v (t j') := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t j = l
      · simp only [ht, reduceIte]
        refine Finset.prod_congr rfl fun j' _ ↦ ?_
        by_cases hj' : j' = j
        · subst hj'; simp [ht]
        · simp [hj']
      · simp only [ht, reduceIte]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ht])
    rw [hrewrite, ← Fintype.prod_sum (f := fun (j' : Fin params.d) (l' : Fin params.L) ↦
      if j' = j then (if l' = l then params.v l else 0) else params.v l'),
      Finset.prod_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj', params.hv_sum]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsplit_t :
      (∑ t : Fin params.d → Fin params.L,
        (∏ i : Q, params.w (sQ i)) * (∏ j' : Fin params.d, params.v (t j')) *
          (1 - ∏ i : Q, (1 - params.p (sQ i) (t j)))) =
      (∏ i : Q, params.w (sQ i)) *
        ∑ l : Fin params.L,
          (∑ t : Fin params.d → Fin params.L,
            if t j = l then ∏ j' : Fin params.d, params.v (t j') else 0) *
            (1 - ∏ i : Q, (1 - params.p (sQ i) l)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    symm
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  rw [hsplit_t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ht_eval l]
  ring

/-! ### 3. Joint Network-and-Risk Probability Space and Summative Ruin Probability -/

/-- Joint probability space `SBMOmega params × RiskOmega params.d` combining the random bipartite
network and the independent Cramér–Lundberg risk processes. -/
abbrev JointOmega (params : RiskParams) := SBMOmega params × RiskOmega params.d

/-- Product probability measure `sbmJointMeasure params ⊗ riskProcessMeasure params` ensuring
independence of the bipartite network from the insurance risk processes. -/
def jointMeasure (params : RiskParams) : Measure (JointOmega params) :=
  (sbmJointMeasure params).prod (riskProcessMeasure params)

theorem jointMeasure_def (params : RiskParams) :
    jointMeasure params = (sbmJointMeasure params).prod (riskProcessMeasure params) := rfl

instance isProbabilityMeasure_jointMeasure (params : RiskParams) :
    IsProbabilityMeasure (jointMeasure params) := by
  unfold jointMeasure
  infer_instance

/-- Summative ruin event `{∃ t ≥ 0, ∑_{i ∈ Q} (R^{(i)}(t) - u^{(i)}) ≥ 0}` for group `Q` with
initial reserves `u : Fin q → ℝ` (`model_setting.tex`, line 76). -/
def summativeRuinEvent (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (u : Fin params.q → ℝ) : Set (JointOmega params) :=
  {ω : JointOmega params |
    ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q ω.1.2.2 ω.2 i t - u i)}

theorem summativeRuinEvent_def (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (u : Fin params.q → ℝ) :
    summativeRuinEvent params rQ Q u =
      {ω : JointOmega params |
        ∃ t : ℝ, 0 ≤ t ∧
          0 ≤ ∑ i ∈ Q, (agentPortfolioProcess params rQ Q ω.1.2.2 ω.2 i t - u i)} := rfl

/-- Summative ruin probability `Ψ^Q(u) = ℙ(∑_{i ∈ Q} (R^{(i)}(t) - u^{(i)}) ≥ 0 for some t ≥ 0)`
(`model_setting.tex`, line 76). -/
def summativeRuinProb (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (u : Fin params.q → ℝ) : ℝ :=
  (jointMeasure params).real (summativeRuinEvent params rQ Q u)

theorem summativeRuinProb_def (params : RiskParams) (rQ : ℝ) (Q : Finset (Fin params.q))
    (u : Fin params.q → ℝ) :
    summativeRuinProb params rQ Q u =
      (jointMeasure params).real (summativeRuinEvent params rQ Q u) := rfl

end Papers.arxiv_2104_05041
