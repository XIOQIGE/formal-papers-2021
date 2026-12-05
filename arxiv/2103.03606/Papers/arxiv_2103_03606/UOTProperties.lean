module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2103_03606.Defs

/-!
# UOT Boundedness, Plan Mass Bounds, and Compactness (`arXiv:2103.03606v1`)

This module formalizes Lemma 2 and Custom Lemmas 2.1 and 2.2 of Fatras, Séjourné, Courty, and
Flamary, *Unbalanced minibatch Optimal Transport; applications to Domain Adaptation*
(`arXiv:2103.03606v1`, Section 4.2 and Appendix B.1.2), under standard Lean axioms, for general
nonnegative weight vectors $\aa, \bb \ge 0$:

1. **Lemma 2 & Custom Lemma 2.1 — UOT and Sinkhorn Upper Bounds** (`\label{app:bounded_plan}`,
   `\label{app:upper_bound_UOT}`, `\label{app:upper_bound}`, `minibatch.tex:68-74`,
   `appendix.tex:201-218`).
2. **Lemma 2 & Custom Lemma 2.2 — Plan Mass Bounds, Existence, and Local/Global Compactness**
   (`\label{app:bounded_plan}`, `\label{app:lemma2_2}`, `appendix.tex:223-252`).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Lemma 2 & Custom Lemma 2.1: Upper Bounds on UOT and Unbalanced Sinkhorn Divergence -/

/-- The UOT upper bound constant (`\label{app:upper_bound}`, `appendix.tex:203`):
$$M_{\aa, \bb}^h = M m_\aa m_\bb + \tau m_\aa \phi(m_\bb) + \tau m_\bb \phi(m_\aa).$$ -/
def uotUpperBound (φ : ℝ → ℝ) (τ M m_a m_b : ℝ) : ℝ :=
  M * m_a * m_b + τ * m_a * φ m_b + τ * m_b * φ m_a

/-- Definitional unfolding of `uotUpperBound`. -/
theorem uotUpperBound_def (φ : ℝ → ℝ) (τ M m_a m_b : ℝ) :
    uotUpperBound φ τ M m_a m_b = M * m_a * m_b + τ * m_a * φ m_b + τ * m_b * φ m_a := rfl

/-- The Unbalanced Sinkhorn Divergence upper bound constant (`appendix.tex:207`):
$$M_{\aa, \bb}^S = 2 M m_\aa m_\bb + \tau m_\aa \phi(m_\bb) + \tau m_\bb \phi(m_\aa) +
  \tau m_\aa \phi(m_\aa) + \tau m_\bb \phi(m_\bb) + \frac{\varepsilon}{2} (m_\aa - m_\bb)^2.$$ -/
noncomputable def sinkhornUpperBound (φ : ℝ → ℝ) (τ ε M m_a m_b : ℝ) : ℝ :=
  2 * M * m_a * m_b + τ * m_a * φ m_b + τ * m_b * φ m_a +
    τ * m_a * φ m_a + τ * m_b * φ m_b + (ε / 2) * (m_a - m_b) ^ 2

/-- Definitional unfolding of `sinkhornUpperBound`. -/
theorem sinkhornUpperBound_def (φ : ℝ → ℝ) (τ ε M m_a m_b : ℝ) :
    sinkhornUpperBound φ τ ε M m_a m_b =
      2 * M * m_a * m_b + τ * m_a * φ m_b + τ * m_b * φ m_a +
        τ * m_a * φ m_a + τ * m_b * φ m_b + (ε / 2) * (m_a - m_b) ^ 2 := rfl

/-- For equal total masses $m_\aa = m_\bb = m$, $M_{m, m}^S = 2 M_{m, m}^h$. -/
theorem sinkhornUpperBound_same_eq_two_mul_uotUpperBound (φ : ℝ → ℝ) (τ ε M m : ℝ) :
    sinkhornUpperBound φ τ ε M m m = 2 * uotUpperBound φ τ M m m := by
  simp only [sinkhornUpperBound_def, uotUpperBound_def]; ring

/-- For nonnegative $\aa \ge 0$, $D_\phi((\aa \otimes \bb)_1 \Vert \aa) = m_\aa \phi(m_\bb)$
(`appendix.tex:212-213`). -/
theorem discreteCsiszarDiv_planLeftMarginal_tensorPlan (φ : ℝ → ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (b : κ → ℝ) :
    discreteCsiszarDiv φ (planLeftMarginal (tensorPlan a b)) a =
      vectorMass a * φ (vectorMass b) := by
  rw [discreteCsiszarDiv_def]
  have hterm (i : ι) :
      (if 0 < a i then φ (planLeftMarginal (tensorPlan a b) i / a i) * a i
        else (recessionConstant φ).toReal * planLeftMarginal (tensorPlan a b) i) =
      φ (vectorMass b) * a i := by
    split_ifs with hai
    · rw [planLeftMarginal_tensorPlan, mul_div_cancel_left₀ _ hai.ne']
    · rw [planLeftMarginal_tensorPlan, le_antisymm (not_lt.mp hai) (ha i),
        zero_mul, mul_zero, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum, ← vectorMass_def, mul_comm]

/-- For nonnegative $\bb \ge 0$, $D_\phi((\aa \otimes \bb)_2 \Vert \bb) = m_\bb \phi(m_\aa)$
(`appendix.tex:212-213`). -/
theorem discreteCsiszarDiv_planRightMarginal_tensorPlan (φ : ℝ → ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) :
    discreteCsiszarDiv φ (planRightMarginal (tensorPlan a b)) b =
      vectorMass b * φ (vectorMass a) := by
  have htr : planRightMarginal (tensorPlan a b) = planLeftMarginal (tensorPlan b a) := by
    ext j; simp [planRightMarginal_apply, planLeftMarginal_apply, tensorPlan_apply, mul_comm]
  rw [htr, discreteCsiszarDiv_planLeftMarginal_tensorPlan φ hb a]

/-- Evaluation of `uotEnergy` at $\Pi = \aa \otimes \bb$ for nonnegative $\aa, \bb \ge 0$
(`appendix.tex:212-213`). -/
theorem uotEnergy_tensorPlan (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    uotEnergy φ τ ε a b C (tensorPlan a b) =
      transportPairing (tensorPlan a b) C +
        τ * vectorMass a * φ (vectorMass b) + τ * vectorMass b * φ (vectorMass a) := by
  rw [uotEnergy_def, discreteCsiszarDiv_planLeftMarginal_tensorPlan φ ha b,
    discreteCsiszarDiv_planRightMarginal_tensorPlan φ a hb, planKLDiv_tensorPlan ha hb]; ring

private lemma transportPairing_le_mul_planTotalMass {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P C : Matrix ι κ ℝ} {M : ℝ} (hP : NonnegPlan P) (hCM : ∀ i j, C i j ≤ M) :
    transportPairing P C ≤ M * planTotalMass P := by
  rw [transportPairing_def, planTotalMass_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hCM i j) (hP i j)

/-- Upper bound on $\mathcal{F}(\aa \otimes \bb, C)$ when $C_{i, j} \le M$ and $\aa, \bb \ge 0$
(`appendix.tex:212-215`). -/
theorem uotEnergy_tensorPlan_le_uotUpperBound (φ : ℝ → ℝ) (τ ε : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} {M : ℝ} (hCM : ∀ i j, C i j ≤ M) :
    uotEnergy φ τ ε a b C (tensorPlan a b) ≤
      uotUpperBound φ τ M (vectorMass a) (vectorMass b) := by
  rw [uotEnergy_tensorPlan φ τ ε ha hb C, uotUpperBound_def]
  have hp := transportPairing_le_mul_planTotalMass (nonnegPlan_tensorPlan ha hb) hCM
  rw [planTotalMass_tensorPlan] at hp; linarith

/-- **Custom Lemma 2.1 (UOT upper bound)** (`\label{app:upper_bound_UOT}`,
`appendix.tex:201-216`). -/
theorem uotValue_le_uotUpperBound {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} {M : ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (hCM : ∀ i j, C i j ≤ M) :
    uotValue φ τ ε a b C ≤ uotUpperBound φ τ M (vectorMass a) (vectorMass b) := by
  have hbdd : BddBelow (uotEnergy φ τ ε a b C '' uotAdmissiblePlanSet φ τ ε a b) :=
    ⟨0, by rintro _ ⟨P, hP, rfl⟩; exact hφ.uotEnergy_nonneg hτ hε ha hb hC0 hP.1⟩
  exact (csInf_le hbdd ⟨tensorPlan a b, tensorPlan_mem_uotAdmissiblePlanSet φ τ ε ha hb, rfl⟩).trans
    (uotEnergy_tensorPlan_le_uotUpperBound φ τ ε ha hb hCM)

/-- **Custom Lemma 2.1 (Absolute UOT upper bound)** (`\label{app:upper_bound_UOT}`,
`appendix.tex:201-204`). -/
theorem abs_uotValue_le_uotUpperBound {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} {M : ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (hCM : ∀ i j, C i j ≤ M) :
    |uotValue φ τ ε a b C| ≤ uotUpperBound φ τ M (vectorMass a) (vectorMass b) := by
  rw [abs_of_nonneg (hφ.uotValue_nonneg hτ hε ha hb hC0)]
  exact uotValue_le_uotUpperBound hφ hτ hε ha hb hC0 hCM

private lemma uotValue_self_le_scaled_tensorPlan {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hma : 0 < vectorMass a)
    {m_b : ℝ} (hmb : 0 ≤ m_b) {C : Matrix ι ι ℝ} {M : ℝ}
    (hC0 : ∀ i i', 0 ≤ C i i') (hCM : ∀ i i', C i i' ≤ M) :
    uotValue φ τ ε a a C ≤ M * vectorMass a * m_b + 2 * τ * vectorMass a * φ m_b +
        ε * vectorMass a ^ 2 * klFun (m_b / vectorMass a) := by
  let r : ℝ := m_b / vectorMass a
  have hr : 0 ≤ r := div_nonneg hmb hma.le
  let P : Matrix ι ι ℝ := tensorPlan a (fun j ↦ r * a j)
  have hrb : ∀ j, 0 ≤ r * a j := fun j ↦ mul_nonneg hr (ha j)
  have hmass_rb : vectorMass (fun j ↦ r * a j) = m_b := by
    rw [vectorMass_def, ← Finset.mul_sum, ← vectorMass_def]; dsimp [r]; field_simp [hma.ne']
  have hP_adm : P ∈ uotAdmissiblePlanSet φ τ ε a a := ⟨nonnegPlan_tensorPlan ha hrb,
    fun _ i j hij ↦ by rcases mul_eq_zero.mp hij with h0 | h0 <;> simp [P, tensorPlan_apply, h0]⟩
  have hbdd : BddBelow (uotEnergy φ τ ε a a C '' uotAdmissiblePlanSet φ τ ε a a) :=
    ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact hφ.uotEnergy_nonneg hτ hε ha ha hC0 hQ.1⟩
  refine (csInf_le hbdd ⟨P, hP_adm, rfl⟩).trans ?_
  have hpair := transportPairing_le_mul_planTotalMass (nonnegPlan_tensorPlan ha hrb) hCM
  rw [planTotalMass_tensorPlan, hmass_rb] at hpair
  have hdiv_l := discreteCsiszarDiv_planLeftMarginal_tensorPlan φ ha (fun j ↦ r * a j)
  rw [hmass_rb] at hdiv_l
  have hdiv_r : discreteCsiszarDiv φ (planRightMarginal P) a = vectorMass a * φ m_b := by
    have heq : planRightMarginal P = planLeftMarginal P := by
      ext i; rw [planRightMarginal_tensorPlan, planLeftMarginal_tensorPlan, hmass_rb]
      dsimp [r]; field_simp [hma.ne']
    rw [heq, hdiv_l]
  have hkl : planKLDiv a a P = vectorMass a ^ 2 * klFun r := by
    rw [planKLDiv_def]
    have hterm (i j : ι) : klFun (P i j / (a i * a j)) * (a i * a j) = klFun r * (a i * a j) := by
      rcases eq_or_lt_of_le (mul_nonneg (ha i) (ha j)) with hij0 | hij
      · rw [← hij0, mul_zero, mul_zero]
      · rw [show P i j = r * (a i * a j) by simp [P, tensorPlan_apply]; ring,
          mul_div_cancel_right₀ _ hij.ne']
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← vectorMass_def]; ring
  rw [uotEnergy_def, hdiv_l, hdiv_r, hkl]; linarith

/-- **Custom Lemma 2.1 (Unconditional Unbalanced Sinkhorn Divergence bound)**
(`\label{app:upper_bound_UOT}`, `appendix.tex:205-218`):
For arbitrary nonnegative $\aa, \bb \ge 0$ with $m_\aa, m_\bb > 0$ and costs in $[0, M]$,
$|S_\phi^{\tau, \varepsilon}(\aa, \bb, C_{XY}, C_{XX}, C_{YY})| \le M_{\aa, \bb}^S$. -/
theorem abs_unbalancedSinkhornDiv_le_sinkhornUpperBound {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hma : 0 < vectorMass a) (hmb : 0 < vectorMass b)
    {C_XY : Matrix ι κ ℝ} {C_XX : Matrix ι ι ℝ} {C_YY : Matrix κ κ ℝ} {M : ℝ}
    (hXY0 : ∀ i j, 0 ≤ C_XY i j) (hXYM : ∀ i j, C_XY i j ≤ M)
    (hXX0 : ∀ i i', 0 ≤ C_XX i i') (hXXM : ∀ i i', C_XX i i' ≤ M)
    (hYY0 : ∀ j j', 0 ≤ C_YY j j') (hYYM : ∀ j j', C_YY j j' ≤ M) :
    |unbalancedSinkhornDiv φ τ ε a b C_XY C_XX C_YY| ≤
      sinkhornUpperBound φ τ ε M (vectorMass a) (vectorMass b) := by
  obtain ⟨i₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hma.ne'
  obtain ⟨j₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmb.ne'
  have hM0 : 0 ≤ M := (hXY0 i₀ j₀).trans (hXYM i₀ j₀)
  have hφa : 0 ≤ φ (vectorMass a) := hφ.nonneg _ hma.le
  have hφb : 0 ≤ φ (vectorMass b) := hφ.nonneg _ hmb.le
  have hXY0' := hφ.uotValue_nonneg hτ hε ha hb hXY0
  have hXX0' := hφ.uotValue_nonneg hτ hε ha ha hXX0
  have hYY0' := hφ.uotValue_nonneg hτ hε hb hb hYY0
  have hXY_le := uotValue_le_uotUpperBound hφ hτ hε ha hb hXY0 hXYM
  have hXX_sc := uotValue_self_le_scaled_tensorPlan hφ hτ hε ha hma hmb.le hXX0 hXXM
  have hYY_sc := uotValue_self_le_scaled_tensorPlan hφ hτ hε hb hmb hma.le hYY0 hYYM
  have hkl_id : (1 / 2 : ℝ) * vectorMass a ^ 2 * klFun (vectorMass b / vectorMass a) +
      (1 / 2 : ℝ) * vectorMass b ^ 2 * klFun (vectorMass a / vectorMass b) =
      (1 / 2 : ℝ) * (vectorMass a - vectorMass b) ^ 2 := by
    rw [klFun_apply, klFun_apply, Real.log_div hmb.ne' hma.ne', Real.log_div hma.ne' hmb.ne']
    field_simp [hma.ne', hmb.ne']; ring
  have hextra : 0 ≤ M * vectorMass a * vectorMass b + τ * vectorMass a * φ (vectorMass a) +
      τ * vectorMass b * φ (vectorMass b) := by positivity
  have hmsq : 0 ≤ (ε / 2) * (vectorMass a - vectorMass b) ^ 2 := by positivity
  rw [unbalancedSinkhornDiv_def, sinkhornUpperBound_def, abs_le]; rw [uotUpperBound_def] at hXY_le
  refine ⟨?_, by linarith⟩
  have hsum : (1 / 2 : ℝ) * uotValue φ τ ε a a C_XX + (1 / 2 : ℝ) * uotValue φ τ ε b b C_YY ≤
      M * vectorMass a * vectorMass b + τ * vectorMass a * φ (vectorMass b) +
        τ * vectorMass b * φ (vectorMass a) +
        ε * ((1 / 2 : ℝ) * vectorMass a ^ 2 * klFun (vectorMass b / vectorMass a) +
          (1 / 2 : ℝ) * vectorMass b ^ 2 * klFun (vectorMass a / vectorMass b)) := by linarith
  rw [hkl_id] at hsum; linarith

/-- Tight equal-weight interval bound for `unbalancedSinkhornDiv` (interval width
$2 M_{\aa, \aa}^h = M_{\aa, \aa}^S$). -/
theorem unbalancedSinkhornDiv_same_mem_Icc {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C_XY C_XX C_YY : Matrix ι ι ℝ} {M : ℝ}
    (hXY0 : ∀ i j, 0 ≤ C_XY i j) (hXYM : ∀ i j, C_XY i j ≤ M)
    (hXX0 : ∀ i i', 0 ≤ C_XX i i') (hXXM : ∀ i i', C_XX i i' ≤ M)
    (hYY0 : ∀ j j', 0 ≤ C_YY j j') (hYYM : ∀ j j', C_YY j j' ≤ M) :
    unbalancedSinkhornDiv φ τ ε a a C_XY C_XX C_YY ∈
      Set.Icc (-uotUpperBound φ τ M (vectorMass a) (vectorMass a))
        (uotUpperBound φ τ M (vectorMass a) (vectorMass a)) := by
  have h1 := hφ.uotValue_nonneg hτ hε ha ha hXY0
  have h2 := hφ.uotValue_nonneg hτ hε ha ha hXX0
  have h3 := hφ.uotValue_nonneg hτ hε ha ha hYY0
  have h4 := uotValue_le_uotUpperBound hφ hτ hε ha ha hXY0 hXYM
  have h5 := uotValue_le_uotUpperBound hφ hτ hε ha ha hXX0 hXXM
  have h6 := uotValue_le_uotUpperBound hφ hτ hε ha ha hYY0 hYYM
  rw [unbalancedSinkhornDiv_def, Set.mem_Icc]
  rw [show (ε / 2) * (vectorMass a - vectorMass a) ^ 2 = 0 by ring, add_zero]
  constructor <;> linarith

/-- When $\varepsilon = 0$ and $C \ge 0$ has zero diagonal,
$\mathrm{OT}_\phi^{\tau, 0}(\aa, \aa, C) = 0$. -/
theorem uotValue_zero_eps_self_eq_zero {φ : ℝ → ℝ} {τ : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : Matrix ι ι ℝ} (hC0 : ∀ i j, 0 ≤ C i j) (hCdiag : ∀ i, C i i = 0) :
    uotValue φ τ 0 a a C = 0 := by
  classical
  refine le_antisymm ?_ (hφ.uotValue_nonneg hτ le_rfl ha ha hC0)
  let P : Matrix ι ι ℝ := Matrix.diagonal a
  have hP_nn : NonnegPlan P := fun i j ↦ by
    dsimp [P]; rw [Matrix.diagonal_apply]; split_ifs with h; exacts [ha i, le_rfl]
  have hP_adm : P ∈ uotAdmissiblePlanSet φ τ 0 a a := ⟨hP_nn, fun _ i j hij ↦ by
    dsimp [P]; rw [Matrix.diagonal_apply]; split_ifs with h
    · subst h; exact mul_self_eq_zero.mp hij
    · rfl⟩
  have hbdd : BddBelow (uotEnergy φ τ 0 a a C '' uotAdmissiblePlanSet φ τ 0 a a) :=
    ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact hφ.uotEnergy_nonneg hτ le_rfl ha ha hC0 hQ.1⟩
  refine (csInf_le hbdd ⟨P, hP_adm, rfl⟩).trans_eq ?_
  have hleft : planLeftMarginal P = a := by
    ext i; simp [P, planLeftMarginal_apply, Matrix.diagonal_apply]
  have hright : planRightMarginal P = a := by
    ext j; simp [P, planRightMarginal_apply, Matrix.diagonal_apply]
  have hpair : transportPairing P C = 0 := by
    rw [transportPairing_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp [P]; rw [Matrix.diagonal_apply]; split_ifs with h
    · subst h; rw [hCdiag i, mul_zero]
    · rw [zero_mul]
  rw [uotEnergy_def, hpair, hleft, hright, hφ.discreteCsiszarDiv_self ha]; ring

/-- When $\varepsilon = 0$ and $C_{XX}, C_{YY} \ge 0$ have zero diagonals,
`unbalancedSinkhornDiv φ τ 0 a b C_XY C_XX C_YY = uotValue φ τ 0 a b C_XY`. -/
theorem unbalancedSinkhornDiv_zero_eps_eq_uotValue {φ : ℝ → ℝ} {τ : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (C_XY : Matrix ι κ ℝ) {C_XX : Matrix ι ι ℝ} {C_YY : Matrix κ κ ℝ}
    (hXX0 : ∀ i i', 0 ≤ C_XX i i') (hXXdiag : ∀ i, C_XX i i = 0)
    (hYY0 : ∀ j j', 0 ≤ C_YY j j') (hYYdiag : ∀ j, C_YY j j = 0) :
    unbalancedSinkhornDiv φ τ 0 a b C_XY C_XX C_YY = uotValue φ τ 0 a b C_XY := by
  rw [unbalancedSinkhornDiv_def, uotValue_zero_eps_self_eq_zero hφ hτ ha hXX0 hXXdiag,
    uotValue_zero_eps_self_eq_zero hφ hτ hb hYY0 hYYdiag]; ring

/-! ### 2. Lemma 2 & Custom Lemma 2.2: Plan Mass Bounds, Existence, and Compactness -/

/-- Liero–Mielke–Savaré's Jensen lower bound on `discreteCsiszarDiv` (`appendix.tex:233`). -/
theorem IsEntropyGenerator.jensen_lower_bound_discreteCsiszarDiv {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hmq : 0 < vectorMass q)
    (hac : recessionConstant φ = ∞ → ∀ i, q i = 0 → p i = 0) :
    vectorMass q * φ (vectorMass p / vectorMass q) ≤ discreteCsiszarDiv φ p q := by
  classical
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ 0 < q i
  let Sc : Finset ι := Finset.univ.filter fun i : ι ↦ ¬ 0 < q i
  have hq_Sc : ∀ i ∈ Sc, q i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hq i)
  have hmq_S : ∑ i ∈ S, q i = vectorMass q := by
    rw [vectorMass_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i),
      Finset.sum_eq_zero hq_Sc, add_zero]
  let p₁ : ℝ := ∑ i ∈ S, p i
  let p₀ : ℝ := ∑ i ∈ Sc, p i
  have hp₁_nn : 0 ≤ p₁ := Finset.sum_nonneg fun i _ ↦ hp i
  have hp₀_nn : 0 ≤ p₀ := Finset.sum_nonneg fun i _ ↦ hp i
  have hmp : vectorMass p = p₁ + p₀ :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i) p).symm
  have hdiv : discreteCsiszarDiv φ p q =
      (∑ i ∈ S, φ (p i / q i) * q i) + (recessionConstant φ).toReal * p₀ := by
    rw [discreteCsiszarDiv_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < q i)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hi).2 hnot
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (Finset.mem_filter.mp hi).2
  have hconv := hφ.convexOn.map_sum_le (t := S) (w := fun i ↦ q i / vectorMass q)
    (p := fun i ↦ p i / q i) (fun i _ ↦ div_nonneg (hq i) hmq.le)
    (by rw [← Finset.sum_div, hmq_S, div_self hmq.ne'])
    (fun i _ ↦ Set.mem_Ici.mpr (div_nonneg (hp i) (hq i)))
  simp only [smul_eq_mul] at hconv
  have harg : (∑ i ∈ S, q i / vectorMass q * (p i / q i)) = p₁ / vectorMass q := by
    have ht : ∀ i ∈ S, q i / vectorMass q * (p i / q i) = p i / vectorMass q := fun i hi ↦ by
      rw [div_mul_div_comm, mul_comm (q i), mul_div_mul_right _ _ (Finset.mem_filter.mp hi).2.ne']
    rw [Finset.sum_congr rfl ht, ← Finset.sum_div]
  rw [harg] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hmq.le
  rw [Finset.mul_sum] at hmul
  have hS_bd : vectorMass q * φ (p₁ / vectorMass q) ≤ ∑ i ∈ S, φ (p i / q i) * q i :=
    hmul.trans_eq (Finset.sum_congr rfl fun i _ ↦ by have hne := hmq.ne'; field_simp [hne])
  rw [hdiv]
  by_cases htop : recessionConstant φ = ∞
  · rw [hmp, show p₀ = 0 from Finset.sum_eq_zero fun i hi ↦ hac htop i (hq_Sc i hi),
      add_zero, mul_zero, add_zero]
    exact hS_bd
  · have hsub := hφ.map_add_le_add_recession htop
      (div_nonneg hp₁_nn hmq.le) (div_nonneg hp₀_nn hmq.le)
    rw [← add_div, ← hmp] at hsub
    have hsm := mul_le_mul_of_nonneg_left hsub hmq.le
    have hrhs : vectorMass q * (φ (p₁ / vectorMass q) +
        (recessionConstant φ).toReal * (p₀ / vectorMass q)) =
        vectorMass q * φ (p₁ / vectorMass q) + (recessionConstant φ).toReal * p₀ := by
      rw [mul_add, ← mul_assoc, mul_comm (vectorMass q) (recessionConstant φ).toReal,
        mul_assoc, mul_div_cancel₀ _ hmq.ne']
    linarith

/-- Jensen total-mass lower bound on `planKLDiv` (`appendix.tex:238`). -/
theorem planKLDiv_ge_mul_klFun_planTotalMass {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hma : 0 < vectorMass a) (hmb : 0 < vectorMass b)
    {P : Matrix ι κ ℝ} (hP : NonnegPlan P) (hac : ∀ i j, a i * b j = 0 → P i j = 0) :
    (vectorMass a * vectorMass b) * klFun (planTotalMass P / (vectorMass a * vectorMass b)) ≤
      planKLDiv a b P := by
  let p' : ι × κ → ℝ := fun x ↦ P x.1 x.2
  let q' : ι × κ → ℝ := fun x ↦ a x.1 * b x.2
  have hmq' : vectorMass q' = vectorMass a * vectorMass b := by
    rw [vectorMass_def, Fintype.sum_prod_type]; exact planTotalMass_tensorPlan a b
  have hmp' : vectorMass p' = planTotalMass P := by
    rw [vectorMass_def, Fintype.sum_prod_type, planTotalMass_def]
  have hkl_eq : discreteCsiszarDiv klFun p' q' = planKLDiv a b P := by
    rw [discreteCsiszarDiv_klFun_eq_discreteKLDiv p' (fun x ↦ mul_nonneg (ha x.1) (hb x.2)),
      discreteKLDiv_def, Fintype.sum_prod_type, planKLDiv_def]
  have hj := isEntropyGenerator_klFun.jensen_lower_bound_discreteCsiszarDiv
    (p := p') (q := q') (fun x ↦ hP x.1 x.2) (fun x ↦ mul_nonneg (ha x.1) (hb x.2))
    (by rw [hmq']; exact mul_pos hma hmb) (fun _ x hx ↦ hac x.1 x.2 hx)
  rwa [hmq', hmp', hkl_eq] at hj

/-- For any entropy generator $\phi$ and slope $0 \le s < \phi'_\infty$, there exists $T > 0$ such
that $s (t - T) \le \phi(t)$ for all $t \ge 0$. -/
theorem IsEntropyGenerator.exists_linear_lower_bound_of_lt_recessionConstant {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ENNReal.ofReal s < recessionConstant φ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ 0, s * (t - T) ≤ φ t := by
  obtain ⟨T, hT2, hTs⟩ := ((eventually_gt_atTop (2 : ℝ)).and
    (hφ.tendsto_recessionConstant.eventually (Ioi_mem_nhds hs))).exists
  have hT1 : 1 < T := lt_trans one_lt_two hT2
  have hT0 : 0 < T := lt_trans zero_lt_one hT1
  have hs_le : s ≤ φ T / (T - 1) :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mp hTs).le.trans
      (div_le_div_of_nonneg_left (hφ.nonneg T hT0.le) (sub_pos.mpr hT1) (by linarith))
  refine ⟨T, hT0, fun t ht ↦ ?_⟩
  by_cases htT : t ≤ T
  · exact (mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr htT)).trans (hφ.nonneg t ht)
  · push Not at htT
    have ht1 : 1 < t := lt_trans hT1 htT
    exact (mul_le_mul_of_nonneg_left (by linarith) hs0).trans
      ((le_div_iff₀ (sub_pos.mpr ht1)).mp
        (hs_le.trans (hφ.monotoneOn_div_sub_one hT1 ht1 htT.le)))

/-- Effective asymptotic linear slope of $\phi$: $1$ if $\phi'_\infty = \infty$, else
$\frac{3}{4} \phi'_\infty$. -/
noncomputable def entropyCoerciveSlope (φ : ℝ → ℝ) : ℝ :=
  @ite _ (recessionConstant φ = ∞) (Classical.propDecidable _) 1
    ((3 / 4 : ℝ) * (recessionConstant φ).toReal)

private lemma entropyCoerciveSlope_nonneg (φ : ℝ → ℝ) : 0 ≤ entropyCoerciveSlope φ := by
  classical unfold entropyCoerciveSlope; split_ifs; exacts [zero_le_one, by positivity]

private lemma entropyCoerciveSlope_pos_of_pos {φ : ℝ → ℝ} (h : 0 < recessionConstant φ) :
    0 < entropyCoerciveSlope φ := by
  classical unfold entropyCoerciveSlope; split_ifs with htop
  · exact zero_lt_one
  · linarith [ENNReal.toReal_pos h.ne' htop]

private lemma exists_entropyCoerciveThreshold {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ 0, entropyCoerciveSlope φ * (t - T) ≤ φ t := by
  classical unfold entropyCoerciveSlope; split_ifs with htop
  · exact hφ.exists_linear_lower_bound_of_lt_recessionConstant zero_le_one
      (by rw [htop]; exact ENNReal.ofReal_lt_top)
  · rcases eq_zero_or_pos (recessionConstant φ) with h0 | hpos
    · exact ⟨1, zero_lt_one, fun t ht ↦ by
        rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]; exact hφ.nonneg t ht⟩
    · have hto : 0 < (recessionConstant φ).toReal := ENNReal.toReal_pos hpos.ne' htop
      refine hφ.exists_linear_lower_bound_of_lt_recessionConstant (by positivity) ?_
      have henn : ENNReal.ofReal ((3 / 4 : ℝ) * (recessionConstant φ).toReal) <
          ENNReal.ofReal (recessionConstant φ).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hto).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal htop] at henn

/-- Threshold $T_\phi > 0$ witnessing
$\mathrm{entropyCoerciveSlope}(\phi) \cdot (t - T_\phi) \le \phi(t)$ for all $t \ge 0$. -/
noncomputable def entropyCoerciveThreshold (φ : ℝ → ℝ) : ℝ :=
  @dite _ (∃ T : ℝ, 0 < T ∧ ∀ t ≥ 0, entropyCoerciveSlope φ * (t - T) ≤ φ t)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 1)

private lemma le_apply_of_entropyCoerciveThreshold {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ)
    {t : ℝ} (ht : 0 ≤ t) : entropyCoerciveSlope φ * (t - entropyCoerciveThreshold φ) ≤ φ t := by
  classical unfold entropyCoerciveThreshold; split_ifs with h
  · exact (Classical.choose_spec h).2 t ht
  · exact absurd (exists_entropyCoerciveThreshold hφ) h

private lemma discreteCsiszarDiv_ge_linear_of_slope {φ : ℝ → ℝ} {s T : ℝ}
    (hlin : ∀ t ≥ 0, s * (t - T) ≤ φ t)
    (hsl : recessionConstant φ ≠ ∞ → s ≤ (recessionConstant φ).toReal)
    {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : recessionConstant φ = ∞ → ∀ i, q i = 0 → p i = 0) :
    s * vectorMass p - (s * T) * vectorMass q ≤ discreteCsiszarDiv φ p q := by
  rw [vectorMass_def, vectorMass_def, discreteCsiszarDiv_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hqi
  · have h1 := mul_le_mul_of_nonneg_right (hlin (p i / q i) (div_nonneg (hp i) hqi.le)) hqi.le
    have h2 : s * (p i / q i - T) * q i = s * p i - s * T * q i :=
      calc s * (p i / q i - T) * q i = s * (p i / q i * q i) - s * T * q i := by ring
        _ = s * p i - s * T * q i := by rw [div_mul_cancel₀ _ hqi.ne']
    linarith
  · have hq0 : q i = 0 := le_antisymm (not_lt.mp hqi) (hq i)
    rw [hq0, mul_zero, sub_zero]
    by_cases htop : recessionConstant φ = ∞
    · rw [hac htop i hq0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hsl htop) (hp i)

private lemma planKLDiv_ge_linear_of_slope {s T : ℝ} (hlin : ∀ t ≥ 0, s * (t - T) ≤ klFun t)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {P : Matrix ι κ ℝ} (hP : NonnegPlan P) (hac : ∀ i j, a i * b j = 0 → P i j = 0) :
    s * planTotalMass P - (s * T) * (vectorMass a * vectorMass b) ≤ planKLDiv a b P := by
  let p' : ι × κ → ℝ := fun x ↦ P x.1 x.2
  let q' : ι × κ → ℝ := fun x ↦ a x.1 * b x.2
  have hd := discreteCsiszarDiv_ge_linear_of_slope hlin
    (fun hfin ↦ absurd recessionConstant_klFun hfin) (p := p') (q := q')
    (fun x ↦ hP x.1 x.2) (fun x ↦ mul_nonneg (ha x.1) (hb x.2)) (fun _ x hx ↦ hac x.1 x.2 hx)
  have hkl_eq : discreteCsiszarDiv klFun p' q' = planKLDiv a b P := by
    rw [discreteCsiszarDiv_klFun_eq_discreteKLDiv p' (fun x ↦ mul_nonneg (ha x.1) (hb x.2)),
      discreteKLDiv_def, Fintype.sum_prod_type, planKLDiv_def]
  have hmp' : vectorMass p' = planTotalMass P := by
    rw [vectorMass_def, Fintype.sum_prod_type, planTotalMass_def]
  have hmq' : vectorMass q' = vectorMass a * vectorMass b := by
    rw [vectorMass_def, Fintype.sum_prod_type]; exact planTotalMass_tensorPlan a b
  rwa [hmp', hmq', hkl_eq] at hd

private lemma klFun_ge_sub_exp_sub_one {t : ℝ} (ht : 0 ≤ t) :
    1 * (t - (Real.exp 1 - 1)) ≤ klFun t := by
  rw [one_mul]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [klFun_zero]; linarith [Real.one_le_exp (zero_le_one' ℝ)]
  · rw [klFun_apply]
    have hexp := Real.add_one_le_exp (1 - Real.log t)
    rw [Real.exp_sub, Real.exp_log hpos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

private lemma mul_planTotalMass_le_transportPairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c_min : ℝ} {C P : Matrix ι κ ℝ} (hC_min : ∀ i j, c_min ≤ C i j) (hP : NonnegPlan P) :
    c_min * planTotalMass P ≤ transportPairing P C := by
  have h := transportPairing_le_mul_planTotalMass (C := -C) (M := -c_min) hP
    fun i j ↦ neg_le_neg (hC_min i j)
  have hneg : transportPairing P (-C) = -transportPairing P C := by
    simp [transportPairing_def, Finset.sum_neg_distrib]
  linarith

private lemma abs_entry_le_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (i : ι) (j : κ) : |C i j| ≤ ‖C‖ := by
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C (i := i) (j := j)

private lemma entry_le_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (i : ι) (j : κ) : C i j ≤ ‖C‖ :=
  (le_abs_self (C i j)).trans (abs_entry_le_norm C i j)

private lemma isOpen_costBox {ι κ : Type*} [Finite ι] [Finite κ] (c_min M : ℝ) :
    IsOpen {C' : Matrix ι κ ℝ | ∀ i j, c_min < C' i j ∧ C' i j < M} := by
  have heq : {C' : Matrix ι κ ℝ | ∀ i j, c_min < C' i j ∧ C' i j < M} =
      ⋂ i : ι, ⋂ j : κ,
        ((fun p : κ → ℝ ↦ p j) ∘ (fun C' : Matrix ι κ ℝ ↦ C' i)) ⁻¹' Set.Ioo c_min M := by
    ext C'; simp [Set.mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage ((continuous_apply j).comp (continuous_apply i))

private lemma planLeftMarginal_eq_zero_of_adm {φ : ℝ → ℝ} {τ ε : ℝ} (hτ : τ ≠ 0)
    (htop : recessionConstant φ = ∞) {ι κ : Type*} [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ uotAdmissiblePlanSet φ τ ε a b)
    {i : ι} (hai : a i = 0) : planLeftMarginal P i = 0 :=
  Finset.sum_eq_zero fun j _ ↦ hP.2 (Or.inr ⟨hτ, htop⟩) i j (by rw [hai, zero_mul])

private lemma planRightMarginal_eq_zero_of_adm {φ : ℝ → ℝ} {τ ε : ℝ} (hτ : τ ≠ 0)
    (htop : recessionConstant φ = ∞) {ι κ : Type*} [Fintype ι]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ uotAdmissiblePlanSet φ τ ε a b)
    {j : κ} (hbj : b j = 0) : planRightMarginal P j = 0 :=
  Finset.sum_eq_zero fun i _ ↦ hP.2 (Or.inr ⟨hτ, htop⟩) i j (by rw [hbj, mul_zero])

/-- Global total-mass upper bound $\tilde{M}$ for optimal UOT plans on bounded costs
$0 \le C \le M$ (`\label{app:lemma2_2}`, `appendix.tex:245-248`). -/
noncomputable def uotPlanMassBound (φ : ℝ → ℝ) (τ ε M m_a m_b : ℝ) : ℝ :=
  (uotUpperBound φ τ M m_a m_b +
    (τ * entropyCoerciveSlope φ * entropyCoerciveThreshold φ * (m_a + m_b) +
      ε * (Real.exp 1 - 1) * (m_a * m_b))) / (2 * τ * entropyCoerciveSlope φ + ε)

/-- Definitional unfolding of `uotPlanMassBound`. -/
theorem uotPlanMassBound_def (φ : ℝ → ℝ) (τ ε M m_a m_b : ℝ) :
    uotPlanMassBound φ τ ε M m_a m_b =
      (uotUpperBound φ τ M m_a m_b +
        (τ * entropyCoerciveSlope φ * entropyCoerciveThreshold φ * (m_a + m_b) +
          ε * (Real.exp 1 - 1) * (m_a * m_b))) / (2 * τ * entropyCoerciveSlope φ + ε) := rfl

/-- Compact box of nonnegative plans $\{P \in \mathbb{R}^{\iota \times \kappa} \mid
\forall i, j,\; 0 \le P_{i, j} \le B\}$ (`appendix.tex:247-250`). -/
def uotPlanCompactBox {ι κ : Type*} (B : ℝ) : Set (Matrix ι κ ℝ) :=
  {P | ∀ i j, P i j ∈ Set.Icc 0 B}

/-- Definitional unfolding of `uotPlanCompactBox`. -/
theorem uotPlanCompactBox_def {ι κ : Type*} (B : ℝ) :
    uotPlanCompactBox (ι := ι) (κ := κ) B = {P | ∀ i j, P i j ∈ Set.Icc 0 B} := rfl

/-- `uotPlanCompactBox B` is compact in `Matrix ι κ ℝ`. -/
theorem isCompact_uotPlanCompactBox {ι κ : Type*} (B : ℝ) :
    IsCompact (uotPlanCompactBox (ι := ι) (κ := κ) B) := by
  have heq : uotPlanCompactBox (ι := ι) (κ := κ) B =
      Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : κ ↦ Set.Icc 0 B := by
    ext P; exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every nonnegative plan $P \ge 0$ satisfies $P_{i, j} \le \mathrm{planTotalMass}\;P$. -/
theorem entry_le_planTotalMass_of_nonnegPlan {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι κ ℝ} (hP : NonnegPlan P) (i : ι) (j : κ) : P i j ≤ planTotalMass P :=
  (Finset.single_le_sum (fun j' _ ↦ hP i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ hP.planLeftMarginal_nonneg i') (Finset.mem_univ i))

/-- Any nonnegative plan $P \ge 0$ with `planTotalMass P ≤ B` belongs to `uotPlanCompactBox B`. -/
theorem mem_uotPlanCompactBox_of_planTotalMass_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι κ ℝ} (hP : NonnegPlan P) {B : ℝ} (hB : planTotalMass P ≤ B) :
    P ∈ uotPlanCompactBox B :=
  fun i j ↦ ⟨hP i j, (entry_le_planTotalMass_of_nonnegPlan hP i j).trans hB⟩

/-- `{P | NonnegPlan P}` is a closed subset of `Matrix ι κ ℝ`. -/
theorem isClosed_nonnegPlan {ι κ : Type*} : IsClosed {P : Matrix ι κ ℝ | NonnegPlan P} := by
  have heq : {P : Matrix ι κ ℝ | NonnegPlan P} =
      ⋂ i : ι, ⋂ j : κ, {P : Matrix ι κ ℝ | 0 ≤ P i j} := by ext P; simp [nonnegPlan_iff]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))

/-- `uotAdmissiblePlanSet φ τ ε a b` is a closed subset of `Matrix ι κ ℝ`. -/
theorem isClosed_uotAdmissiblePlanSet (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*}
    (a : ι → ℝ) (b : κ → ℝ) : IsClosed (uotAdmissiblePlanSet φ τ ε a b) := by
  by_cases hcond : ε ≠ 0 ∨ (τ ≠ 0 ∧ recessionConstant φ = ∞)
  · have heq : uotAdmissiblePlanSet φ τ ε a b = {P | NonnegPlan P} ∩
        ⋂ (i : ι) (j : κ) (_ : a i * b j = 0), {P : Matrix ι κ ℝ | P i j = 0} := by
      ext P
      simp only [mem_uotAdmissiblePlanSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, hcond, true_imp_iff]
    rw [heq]; exact isClosed_nonnegPlan.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_eq ((continuous_apply j).comp (continuous_apply i))
        continuous_const)
  · have heq : uotAdmissiblePlanSet φ τ ε a b = {P | NonnegPlan P} := by
      ext P
      simp only [mem_uotAdmissiblePlanSet_iff, Set.mem_ofPred_eq, hcond, false_imp_iff, and_true]
    rw [heq]; exact isClosed_nonnegPlan

/-- Continuity of `P ↦ uotEnergy φ τ ε a b C P` on `uotAdmissiblePlanSet φ τ ε a b`. -/
theorem continuousOn_uotEnergy {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) (τ ε : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    ContinuousOn (uotEnergy φ τ ε a b C) (uotAdmissiblePlanSet φ τ ε a b) := by
  let A := uotAdmissiblePlanSet φ τ ε a b
  have hP_entry (i : ι) (j : κ) : Continuous (fun P : Matrix ι κ ℝ ↦ P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hpair : ContinuousOn (fun P : Matrix ι κ ℝ ↦ transportPairing P C) A :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (hP_entry i j).mul continuous_const).continuousOn
  have hleft_cont (i : ι) : Continuous (fun P : Matrix ι κ ℝ ↦ planLeftMarginal P i) :=
    continuous_finsetSum Finset.univ fun j _ ↦ hP_entry i j
  have hright_cont (j : κ) : Continuous (fun P : Matrix ι κ ℝ ↦ planRightMarginal P j) :=
    continuous_finsetSum Finset.univ fun i _ ↦ hP_entry i j
  have hdiv_left : ContinuousOn (fun P : Matrix ι κ ℝ ↦ discreteCsiszarDiv φ (planLeftMarginal P) a)
      A := by
    simp_rw [discreteCsiszarDiv_def]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    split_ifs with hai
    · exact (hφ.continuousOn.comp (s := A) ((hleft_cont i).div_const (a i)).continuousOn
        fun P (hP : P ∈ A) ↦ Set.mem_Ici.mpr
          (div_nonneg (hP.1.planLeftMarginal_nonneg i) hai.le)).mul continuousOn_const
    · exact (continuous_const.mul (hleft_cont i)).continuousOn
  have hdiv_right :
      ContinuousOn (fun P : Matrix ι κ ℝ ↦ discreteCsiszarDiv φ (planRightMarginal P) b) A := by
    simp_rw [discreteCsiszarDiv_def]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    split_ifs with hbj
    · exact (hφ.continuousOn.comp (s := A) ((hright_cont j).div_const (b j)).continuousOn
        fun P (hP : P ∈ A) ↦ Set.mem_Ici.mpr
          (div_nonneg (hP.1.planRightMarginal_nonneg j) hbj.le)).mul continuousOn_const
    · exact (continuous_const.mul (hright_cont j)).continuousOn
  have hkl : ContinuousOn (fun P : Matrix ι κ ℝ ↦ planKLDiv a b P) A := by
    simp_rw [planKLDiv_def]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_klFun.comp ((hP_entry i j).div_const (a i * b j))).mul
        continuous_const).continuousOn
  exact (((hpair.add (continuousOn_const.mul hdiv_left)).add
    (continuousOn_const.mul hdiv_right)).add (continuousOn_const.mul hkl)).congr fun _ _ ↦ rfl

/-- For any optimal UOT plan $P \in \mathrm{uotOptimalPlanSet}$, `uotValue` equals `uotEnergy P`. -/
theorem uotValue_eq_uotEnergy_of_mem_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ}
    (hP : P ∈ uotOptimalPlanSet φ τ ε a b C) :
    uotValue φ τ ε a b C = uotEnergy φ τ ε a b C P :=
  IsLeast.csInf_eq ⟨⟨P, hP.1, rfl⟩, by rintro _ ⟨P', hP', rfl⟩; exact hP.2 hP'⟩

/-- Any admissible plan $P$ attaining `uotValue` (when `uotEnergy` is bounded below on
`uotAdmissiblePlanSet`) belongs to `uotOptimalPlanSet`. -/
theorem mem_uotOptimalPlanSet_of_uotEnergy_eq_uotValue {φ : ℝ → ℝ} {τ ε : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ}
    (hbdd : BddBelow (uotEnergy φ τ ε a b C '' uotAdmissiblePlanSet φ τ ε a b))
    (hP : P ∈ uotAdmissiblePlanSet φ τ ε a b)
    (heq : uotEnergy φ τ ε a b C P = uotValue φ τ ε a b C) :
    P ∈ uotOptimalPlanSet φ τ ε a b C :=
  ⟨hP, fun P' hP' ↦ by rw [heq]; exact csInf_le hbdd ⟨P', hP', rfl⟩⟩

private lemma uotEnergy_ge_coercive_linear {φ : ℝ → ℝ} {τ ε c_min : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} (hC_min : ∀ i j, c_min ≤ C i j)
    {P : Matrix ι κ ℝ} (hP : P ∈ uotAdmissiblePlanSet φ τ ε a b) :
    (c_min + 2 * τ * entropyCoerciveSlope φ + ε) * planTotalMass P -
        (τ * entropyCoerciveSlope φ * entropyCoerciveThreshold φ * (vectorMass a + vectorMass b) +
          ε * (Real.exp 1 - 1) * (vectorMass a * vectorMass b)) ≤
      uotEnergy φ τ ε a b C P := by
  classical
  have hpair := mul_planTotalMass_le_transportPairing hC_min hP.1
  have hsl : recessionConstant φ ≠ ∞ → entropyCoerciveSlope φ ≤ (recessionConstant φ).toReal := by
    intro hfin; unfold entropyCoerciveSlope; split_ifs with htop
    · exact absurd htop hfin
    · linarith [ENNReal.toReal_nonneg (a := recessionConstant φ)]
  have hτ_div : 2 * τ * entropyCoerciveSlope φ * planTotalMass P -
      τ * entropyCoerciveSlope φ * entropyCoerciveThreshold φ * (vectorMass a + vectorMass b) ≤
      τ * discreteCsiszarDiv φ (planLeftMarginal P) a +
        τ * discreteCsiszarDiv φ (planRightMarginal P) b := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp
    · have hleft := discreteCsiszarDiv_ge_linear_of_slope
        (fun _ ht ↦ le_apply_of_entropyCoerciveThreshold hφ ht) hsl hP.1.planLeftMarginal_nonneg ha
        (fun htop _ hai ↦ planLeftMarginal_eq_zero_of_adm hτ_pos.ne' htop hP hai)
      have hright := discreteCsiszarDiv_ge_linear_of_slope
        (fun _ ht ↦ le_apply_of_entropyCoerciveThreshold hφ ht) hsl hP.1.planRightMarginal_nonneg hb
        (fun htop _ hbj ↦ planRightMarginal_eq_zero_of_adm hτ_pos.ne' htop hP hbj)
      rw [vectorMass_planLeftMarginal] at hleft; rw [vectorMass_planRightMarginal] at hright
      linarith [mul_le_mul_of_nonneg_left hleft hτ, mul_le_mul_of_nonneg_left hright hτ]
  have hε_kl : ε * planTotalMass P - ε * (Real.exp 1 - 1) * (vectorMass a * vectorMass b) ≤
      ε * planKLDiv a b P := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp
    · linarith [mul_le_mul_of_nonneg_left
        (planKLDiv_ge_linear_of_slope (fun _ ht ↦ klFun_ge_sub_exp_sub_one ht)
          ha hb hP.1 (hP.2 (Or.inl hε_pos.ne'))) hε]
  rw [uotEnergy_def]; linarith

private lemma two_mul_entropyCoerciveSlope_add_eps_pos {φ : ℝ → ℝ} {τ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε) :
    0 < 2 * τ * entropyCoerciveSlope φ + ε := by
  have hsl0 := entropyCoerciveSlope_nonneg φ
  rcases hcoerc with ⟨hτ_pos, hrec_pos⟩ | hε_pos
  · have hsl_pos := entropyCoerciveSlope_pos_of_pos hrec_pos; nlinarith
  · nlinarith

private lemma exists_mem_uotOptimalPlanSet_of_linear_coercive {φ : ℝ → ℝ} (τ ε : ℝ) {η K₀ M : ℝ}
    (hφ : IsEntropyGenerator φ) (hη : 0 < η) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hCM : ∀ i j, C i j ≤ M)
    (hlow : ∀ P ∈ uotAdmissiblePlanSet φ τ ε a b,
      η * planTotalMass P - K₀ ≤ uotEnergy φ τ ε a b C P) :
    let B := (uotUpperBound φ τ M (vectorMass a) (vectorMass b) + K₀) / η
    (uotOptimalPlanSet φ τ ε a b C).Nonempty ∧
      uotOptimalPlanSet φ τ ε a b C ⊆ uotPlanCompactBox B := by
  intro B
  have hten_adm := tensorPlan_mem_uotAdmissiblePlanSet φ τ ε ha hb
  have hten_E := uotEnergy_tensorPlan_le_uotUpperBound φ τ ε ha hb hCM
  have hmass_le {P : Matrix ι κ ℝ} (hP : P ∈ uotAdmissiblePlanSet φ τ ε a b)
      (hPE : uotEnergy φ τ ε a b C P ≤ uotUpperBound φ τ M (vectorMass a) (vectorMass b)) :
      planTotalMass P ≤ B := by
    have hl := hlow P hP; dsimp only [B]; rw [le_div_iff₀ hη, mul_comm]; linarith
  let K : Set (Matrix ι κ ℝ) := uotAdmissiblePlanSet φ τ ε a b ∩ uotPlanCompactBox B
  have hK_comp : IsCompact K :=
    (isCompact_uotPlanCompactBox B).inter_left (isClosed_uotAdmissiblePlanSet φ τ ε a b)
  have hten_K : tensorPlan a b ∈ K :=
    ⟨hten_adm, mem_uotPlanCompactBox_of_planTotalMass_le hten_adm.1 (hmass_le hten_adm hten_E)⟩
  obtain ⟨P_opt, hP_K, hP_min_K⟩ := hK_comp.exists_isMinOn ⟨tensorPlan a b, hten_K⟩
    ((continuousOn_uotEnergy hφ τ ε a b C).mono Set.inter_subset_left)
  have hP_opt : P_opt ∈ uotOptimalPlanSet φ τ ε a b C := by
    refine ⟨hP_K.1, fun P hP ↦ ?_⟩
    by_cases hPB : P ∈ uotPlanCompactBox B
    · exact hP_min_K ⟨hP, hPB⟩
    · exact ((hP_min_K hten_K).trans hten_E).trans
        (not_le.mp fun hle ↦ hPB
          (mem_uotPlanCompactBox_of_planTotalMass_le hP.1 (hmass_le hP hle))).le
  exact ⟨⟨P_opt, hP_opt⟩, fun P hP ↦ mem_uotPlanCompactBox_of_planTotalMass_le hP.1.1
    (hmass_le hP.1 ((hP.2 hten_adm).trans hten_E))⟩

/-- Any optimal UOT plan under $0 \le C \le M$ and $(\tau > 0 \land \phi'_\infty > 0) \lor
\varepsilon > 0$ has total mass at most `uotPlanMassBound` (`appendix.tex:245-250`). -/
theorem uotOptimalPlan_totalMass_le {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ}
    (hC0 : ∀ i j, 0 ≤ C i j) (hCM : ∀ i j, C i j ≤ M)
    {P : Matrix ι κ ℝ} (hP : P ∈ uotOptimalPlanSet φ τ ε a b C) :
    planTotalMass P ≤ uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b) := by
  have hη := two_mul_entropyCoerciveSlope_add_eps_pos hτ hε hcoerc
  have hlow := uotEnergy_ge_coercive_linear hφ hτ hε ha hb hC0 hP.1; rw [zero_add] at hlow
  have hle_U := (hP.2 (tensorPlan_mem_uotAdmissiblePlanSet φ τ ε ha hb)).trans
    (uotEnergy_tensorPlan_le_uotUpperBound φ τ ε ha hb hCM)
  rw [uotPlanMassBound_def, le_div_iff₀ hη, mul_comm]; linarith

/-- **Custom Lemma 2.2 (Global compact containment)** (`\label{app:lemma2_2}`,
`appendix.tex:223-250`). -/
theorem uotOptimalPlanSet_subset_uotPlanCompactBox {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ}
    (hC0 : ∀ i j, 0 ≤ C i j) (hCM : ∀ i j, C i j ≤ M) :
    uotOptimalPlanSet φ τ ε a b C ⊆
      uotPlanCompactBox (uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)) :=
  fun _ hP ↦ mem_uotPlanCompactBox_of_planTotalMass_le hP.1.1
    (uotOptimalPlan_totalMass_le hφ hτ hε hcoerc ha hb hC0 hCM hP)

/-- **Custom Lemma 2.2 (Uniform global compact box over $0 \le C \le M$)**
(`\label{app:lemma2_2}`, `appendix.tex:224-250`). -/
theorem exists_global_compact_box_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ∃ K : Set (Matrix ι κ ℝ), IsCompact K ∧
      ∀ C : Matrix ι κ ℝ, (∀ i j, 0 ≤ C i j) → (∀ i j, C i j ≤ M) →
        (uotOptimalPlanSet φ τ ε a b C).Nonempty ∧ uotOptimalPlanSet φ τ ε a b C ⊆ K := by
  let B : ℝ := uotPlanMassBound φ τ ε M (vectorMass a) (vectorMass b)
  refine ⟨uotPlanCompactBox B, isCompact_uotPlanCompactBox B, fun C hC0 hCM ↦ ?_⟩
  have hη := two_mul_entropyCoerciveSlope_add_eps_pos hτ hε hcoerc
  exact exists_mem_uotOptimalPlanSet_of_linear_coercive τ ε hφ hη ha hb hCM fun P hP ↦ by
    have h := uotEnergy_ge_coercive_linear hφ hτ hε ha hb hC0 hP; rwa [zero_add] at h

/-- `uotOptimalPlanSet` is a closed subset of `Matrix ι κ ℝ`. -/
theorem isClosed_uotOptimalPlanSet {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) (τ ε : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    IsClosed (uotOptimalPlanSet φ τ ε a b C) := by
  let A := uotAdmissiblePlanSet φ τ ε a b
  have heq : uotOptimalPlanSet φ τ ε a b C =
      A ∩ ⋂ P' ∈ A, (A ∩ uotEnergy φ τ ε a b C ⁻¹' Set.Iic (uotEnergy φ τ ε a b C P')) := by
    ext P
    simp only [uotOptimalPlanSet_def, A, IsMinOn, IsMinFilter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Filter.eventually_principal]
    exact ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, fun P' hP' ↦ ⟨hP, hmin P' hP'⟩⟩,
      fun ⟨hP, hmin⟩ ↦ ⟨hP, fun P' hP' ↦ (hmin P' hP').2⟩⟩
  rw [heq]
  have hA := isClosed_uotAdmissiblePlanSet φ τ ε a b
  exact hA.inter (isClosed_biInter fun P' _ ↦
    (continuousOn_uotEnergy hφ τ ε a b C).preimage_isClosed_of_isClosed hA isClosed_Iic)

/-- **Lemma 2 & Custom Lemma 2.2 (Existence of an optimal UOT plan)**
(`\label{app:bounded_plan}`, `\label{app:lemma2_2}`, `minibatch.tex:68-74`,
`appendix.tex:223-250`). -/
theorem nonempty_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    (uotOptimalPlanSet φ τ ε a b C).Nonempty := by
  obtain ⟨_, _, h⟩ := exists_global_compact_box_uotOptimalPlanSet (M := ‖C‖) hφ hτ hε hcoerc ha hb
  exact (h C hC0 (entry_le_norm C)).1

/-- **Lemma 2 (Compactness of the set of optimal UOT transport plans)**
(`\label{app:bounded_plan}`, `minibatch.tex:68-74`, `appendix.tex:273`). -/
theorem isCompact_uotOptimalPlanSet {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    IsCompact (uotOptimalPlanSet φ τ ε a b C) := by
  obtain ⟨K, hK, h⟩ := exists_global_compact_box_uotOptimalPlanSet (M := ‖C‖) hφ hτ hε hcoerc ha hb
  exact hK.of_isClosed_subset (isClosed_uotOptimalPlanSet hφ τ ε a b C)
    (h C hC0 (entry_le_norm C)).2

/-- Under superlinear penalties ($\varepsilon > 0$ or $(\tau > 0 \land \phi'_\infty = \infty)$),
every cost matrix $C$ (even with negative entries) has an open neighborhood whose optimal UOT
plan sets are nonempty and uniformly contained in a compact box `uotPlanCompactBox B`. -/
theorem exists_open_nhds_superlinear_subset_box {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hsup : 0 < ε ∨ (0 < τ ∧ recessionConstant φ = ∞))
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (C : Matrix ι κ ℝ) :
    ∃ (U : Set (Matrix ι κ ℝ)) (B : ℝ), IsOpen U ∧ C ∈ U ∧ 0 ≤ B ∧
      ∀ C' ∈ U, (uotOptimalPlanSet φ τ ε a b C').Nonempty ∧
        uotOptimalPlanSet φ τ ε a b C' ⊆ uotPlanCompactBox B := by
  let c_min : ℝ := -‖C‖ - 1
  let M : ℝ := ‖C‖ + 1
  let U : Set (Matrix ι κ ℝ) := {C' | ∀ i j, c_min < C' i j ∧ C' i j < M}
  have hCU : C ∈ U := fun i j ↦
    ⟨by linarith [neg_le_of_abs_le (abs_entry_le_norm C i j)],
      by linarith [entry_le_norm C i j]⟩
  have hpen : ∃ K₀ : ℝ, ∀ P ∈ uotAdmissiblePlanSet φ τ ε a b,
      (1 - c_min) * planTotalMass P - K₀ ≤
        τ * discreteCsiszarDiv φ (planLeftMarginal P) a +
          τ * discreteCsiszarDiv φ (planRightMarginal P) b + ε * planKLDiv a b P := by
    rcases hsup with hε_pos | ⟨hτ_pos, htop⟩
    · let s : ℝ := (1 - c_min) / ε
      have hs0 : 0 ≤ s := div_nonneg (by dsimp [c_min]; linarith [norm_nonneg C]) hε_pos.le
      obtain ⟨T, _, hlin⟩ :=
        isEntropyGenerator_klFun.exists_linear_lower_bound_of_lt_recessionConstant
          hs0 (by rw [recessionConstant_klFun]; exact ENNReal.ofReal_lt_top)
      refine ⟨ε * s * T * (vectorMass a * vectorMass b), fun P hP ↦ ?_⟩
      have hkl := mul_le_mul_of_nonneg_left
        (planKLDiv_ge_linear_of_slope hlin ha hb hP.1 (hP.2 (Or.inl hε_pos.ne'))) hε_pos.le
      have hεs : ε * (s * planTotalMass P) = (1 - c_min) * planTotalMass P := by
        rw [← mul_assoc, mul_div_cancel₀ _ hε_pos.ne']
      have hdiv0 := add_nonneg
        (mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg (q := a) hP.1.planLeftMarginal_nonneg))
        (mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg (q := b) hP.1.planRightMarginal_nonneg))
      linarith
    · let s : ℝ := (1 - c_min) / (2 * τ)
      have hs0 : 0 ≤ s := div_nonneg (by dsimp [c_min]; linarith [norm_nonneg C]) (by positivity)
      obtain ⟨T, _, hlin⟩ := hφ.exists_linear_lower_bound_of_lt_recessionConstant hs0
        (by rw [htop]; exact ENNReal.ofReal_lt_top)
      refine ⟨τ * s * T * (vectorMass a + vectorMass b), fun P hP ↦ ?_⟩
      have hl := discreteCsiszarDiv_ge_linear_of_slope hlin (fun hfin ↦ absurd htop hfin)
        hP.1.planLeftMarginal_nonneg ha
        (fun _ _ hai ↦ planLeftMarginal_eq_zero_of_adm hτ_pos.ne' htop hP hai)
      have hr := discreteCsiszarDiv_ge_linear_of_slope hlin (fun hfin ↦ absurd htop hfin)
        hP.1.planRightMarginal_nonneg hb
        (fun _ _ hbj ↦ planRightMarginal_eq_zero_of_adm hτ_pos.ne' htop hP hbj)
      rw [vectorMass_planLeftMarginal] at hl; rw [vectorMass_planRightMarginal] at hr
      have h2τs : 2 * (τ * (s * planTotalMass P)) = (1 - c_min) * planTotalMass P :=
        calc 2 * (τ * (s * planTotalMass P)) = (2 * τ * s) * planTotalMass P := by ring
          _ = (1 - c_min) * planTotalMass P := by rw [mul_div_cancel₀ _ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hl hτ, mul_le_mul_of_nonneg_left hr hτ,
        mul_nonneg hε (planKLDiv_nonneg ha hb hP.1)]
  obtain ⟨K₀, hK₀⟩ := hpen
  let B₀ : ℝ := (uotUpperBound φ τ M (vectorMass a) (vectorMass b) + K₀) / 1
  refine ⟨U, max 0 B₀, isOpen_costBox c_min M, hCU, le_max_left 0 B₀, fun C' hC' ↦ ?_⟩
  have hres := exists_mem_uotOptimalPlanSet_of_linear_coercive τ ε (η := 1) (K₀ := K₀) (M := M)
    hφ zero_lt_one ha hb (fun i j ↦ (hC' i j).2.le) fun P hP ↦ by
      rw [uotEnergy_def]
      linarith [mul_planTotalMass_le_transportPairing (fun i j ↦ (hC' i j).1.le) hP.1, hK₀ P hP]
  exact ⟨hres.1, hres.2.trans fun P hP i j ↦ ⟨(hP i j).1, (hP i j).2.trans (le_max_right 0 B₀)⟩⟩

/-- Every nonnegative cost matrix $C \ge 0$ has an open neighborhood whose optimal UOT plan sets
are nonempty and uniformly contained in a compact box `uotPlanCompactBox B`
(`appendix.tex:223-252`). -/
theorem exists_open_nhds_uotOptimalPlanSet_subset_box {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    ∃ (U : Set (Matrix ι κ ℝ)) (B : ℝ), IsOpen U ∧ C ∈ U ∧ 0 ≤ B ∧
      ∀ C' ∈ U, (uotOptimalPlanSet φ τ ε a b C').Nonempty ∧
        uotOptimalPlanSet φ τ ε a b C' ⊆ uotPlanCompactBox B := by
  let c_min : ℝ := -(τ * entropyCoerciveSlope φ + ε / 2)
  have hη₀ := two_mul_entropyCoerciveSlope_add_eps_pos hτ hε hcoerc
  have hc_min_neg : c_min < 0 := by dsimp [c_min]; linarith
  have hη : 0 < c_min + 2 * τ * entropyCoerciveSlope φ + ε := by dsimp [c_min]; linarith
  let M : ℝ := ‖C‖ + 1
  let U : Set (Matrix ι κ ℝ) := {C' | ∀ i j, c_min < C' i j ∧ C' i j < M}
  have hCU : C ∈ U := fun i j ↦
    ⟨hc_min_neg.trans_le (hC0 i j), by dsimp [M]; linarith [entry_le_norm C i j]⟩
  let K₀ : ℝ :=
    τ * entropyCoerciveSlope φ * entropyCoerciveThreshold φ * (vectorMass a + vectorMass b) +
      ε * (Real.exp 1 - 1) * (vectorMass a * vectorMass b)
  let B₀ : ℝ := (uotUpperBound φ τ M (vectorMass a) (vectorMass b) + K₀) /
    (c_min + 2 * τ * entropyCoerciveSlope φ + ε)
  refine ⟨U, max 0 B₀, isOpen_costBox c_min M, hCU, le_max_left 0 B₀, fun C' hC' ↦ ?_⟩
  have hres := exists_mem_uotOptimalPlanSet_of_linear_coercive τ ε hφ hη ha hb
    (fun i j ↦ (hC' i j).2.le)
    (fun P hP ↦ uotEnergy_ge_coercive_linear hφ hτ hε ha hb (fun i j ↦ (hC' i j).1.le) hP)
  exact ⟨hres.1, hres.2.trans fun P hP i j ↦ ⟨(hP i j).1, (hP i j).2.trans (le_max_right 0 B₀)⟩⟩

/-- **Custom Lemma 2.2 (Local compact containment in a neighborhood of $C \ge 0$)**
(`\label{app:lemma2_2}`, `appendix.tex:223-252`). -/
theorem exists_open_nhds_uotOptimalPlanSet_subset_compact {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : Matrix ι κ ℝ} (hC0 : ∀ i j, 0 ≤ C i j) :
    ∃ U ∈ 𝓝 C, ∃ K : Set (Matrix ι κ ℝ), IsCompact K ∧
      ∀ C' ∈ U, (uotOptimalPlanSet φ τ ε a b C').Nonempty ∧
        uotOptimalPlanSet φ τ ε a b C' ⊆ K := by
  obtain ⟨U, B, hU_open, hCU, _, hU⟩ :=
    exists_open_nhds_uotOptimalPlanSet_subset_box hφ hτ hε hcoerc ha hb hC0
  exact ⟨U, hU_open.mem_nhds hCU, uotPlanCompactBox B, isCompact_uotPlanCompactBox B, hU⟩

end Papers.arxiv_2103_03606
