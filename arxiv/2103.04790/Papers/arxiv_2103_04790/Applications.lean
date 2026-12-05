module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04790.BinaryAndApplications
public import PaperLib.Optimization.Minimax.StochasticMinimax
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4 Applications: Transportation Decision Problem and Binary DRMKP

This file formalizes the two mathematical models and reformulations in Section 4 of
Yining Gu and Yanjun Wang, *Distributionally Robust Joint Chance-Constrained Programming with
Wasserstein Metric* (`arXiv:2103.04790`):

- **Section 4.1 (Distributionally robust chance-constrained transportation problem, eqs. (33)–(36),
  `Manuscript.tex:609–661`)**:
  - `transportFlows`, `transportCost`, `rectSupport`, `transportConstraint`: the two-stage minimum
    transportation cost `f(ξ, a, b)` and chance-constraint function `z - f(ξ, a, b)` on the
    rectangular uncertainty support `Ξ = {ξ | 0 ≤ ξ ≤ d}`.
  - `transport_constraint_A1`: verifies Assumption `(A1)` (`z - f(ξ, a, b)` is convex and
    continuous in `ξ` and concave in `(a, b, z)` on balanced nonnegative supply–demand vectors).
  - `drw_transport_eq_Z_C2_tilde`: proves exact equivalence between the `L₁`-Wasserstein CVaR
    approximation `Z_C2_tilde` for problem (33) and the linear program (34a)–(34g) via Kneser–Fan
    minimax (`Optimization.forall_exists_le_iff_exists_forall_le_kneser`) and box LP duality.
  - `saa_transport_eq_milp`: proves exact equivalence between the sample average approximation
    (35a)–(35d) and its Big-M MILP reformulation (36a)–(36f).
- **Section 4.2 (Example 2: Binary DRMKP, eqs. (38)–(39), `Manuscript.tex:689–720`)**:
  - `drmkpA`, `drmkpEquiv`, `IsDRMKP39Feasible`, `Z_DRMKP_39`: the `L₂`-Wasserstein binary
    multidimensional knapsack MISOCP (39a)–(39g) parameterized by scaling upper bounds `M`.
  - `example2_drmkp_misocp_nonzero_eq`: proves exactness of (39) with the paper's `M_t = ε / δ`
    for all nonzero binary vectors `x ∈ {0, 1}^n \ {0}`.
  - `example2_drmkp_misocp_repaired_eq`: proves exactness of (39) for all `x ∈ {0, 1}^n`
    (including `x = 0`) with the repaired bound `M_t = max (ε / δ) (1 / b_t)`, together with
    inner-approximation validity `⊆ S ∩ Z_D`.
  - `section4_nondegenerate_witness`: concrete joint witnesses (`T = 2`, `N = 2`, `δ > 0`,
    `0 < ε < 1`) for both the transportation DRW model and binary DRMKP.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open MeasureTheory Set
open scoped ENNReal Matrix BigOperators

/-! ### Helper dual-norm identities for `L₁` and `L₂` norms -/

section DualNormIdentities

/-- Dual norm of `L₁` (`PiLp 1`) is `L_∞`: `dualNorm e v ≤ c ↔ 0 ≤ c ∧ ∀ r, |v r| ≤ c`. -/
theorem dualNorm_l1_le_iff {k : ℕ} (v : Fin k → ℝ) (c : ℝ) :
    dualNorm (WithLp.linearEquiv 1 ℝ (Fin k → ℝ)) v ≤ c ↔ 0 ≤ c ∧ ∀ r : Fin k, |v r| ≤ c := by
  let e : PiLp 1 (fun _ : Fin k ↦ ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := WithLp.linearEquiv 1 ℝ (Fin k → ℝ)
  constructor
  · intro hle
    refine ⟨(dualNorm_nonneg e v).trans hle, fun r ↦ ?_⟩
    let u : PiLp 1 (fun _ : Fin k ↦ ℝ) := WithLp.toLp 1 (Pi.single r (1 : ℝ))
    have hu_norm : ‖u‖ = 1 := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp only [u, ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro habs; exact absurd (Finset.mem_univ r) habs
    have hbound := ContinuousLinearMap.le_opNorm (Optimization.coordDotFunctional e v) u
    rw [Optimization.coordDotFunctional_apply, ← dualNorm_def, hu_norm, mul_one] at hbound
    have hdot : v ⬝ᵥ e u = v r := by
      simp [e, u, dotProduct]
    rw [hdot, Real.norm_eq_abs] at hbound
    exact hbound.trans hle
  · rintro ⟨hc, hvr⟩
    rw [dualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ ?_
    rw [Optimization.coordDotFunctional_apply, Real.norm_eq_abs]
    have hu_norm : ‖u‖ = ∑ r : Fin k, |u r| := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp [Real.norm_eq_abs]
    calc |v ⬝ᵥ e u|
        = |∑ r : Fin k, v r * u r| := rfl
      _ ≤ ∑ r : Fin k, |v r * u r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin k, |v r| * |u r| := by simp only [abs_mul]
      _ ≤ ∑ r : Fin k, c * |u r| :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hvr r) (abs_nonneg _)
      _ = c * ∑ r : Fin k, |u r| := (Finset.mul_sum _ _ _).symm
      _ = c * ‖u‖ := by rw [hu_norm]

/-- Dual norm of `L₂` (`EuclideanSpace ℝ (Fin k)`) is `L₂` itself. -/
theorem dualNorm_l2_eq {k : ℕ} (v : Fin k → ℝ) :
    dualNorm (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)) v = ‖WithLp.toLp 2 v‖ := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] (Fin k → ℝ) := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  apply le_antisymm
  · rw [dualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    rw [Optimization.coordDotFunctional_apply, Real.norm_eq_abs]
    have hinner : v ⬝ᵥ e u = @inner ℝ _ _ (WithLp.toLp 2 v) u := by
      simp [e, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    rw [hinner]
    exact abs_real_inner_le_norm (WithLp.toLp 2 v) u
  · by_cases hv : ‖WithLp.toLp 2 v‖ = 0
    · rw [hv]; exact dualNorm_nonneg e v
    · have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
      have hbound := ContinuousLinearMap.le_opNorm (Optimization.coordDotFunctional e v) u
      rw [Optimization.coordDotFunctional_apply, ← dualNorm_def, Real.norm_eq_abs] at hbound
      have hdot : v ⬝ᵥ e u = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [e, u, Real.norm_eq_abs, sq]
      rw [hdot, abs_of_nonneg (sq_nonneg _), sq] at hbound
      exact le_of_mul_le_mul_right hbound hv_pos

end DualNormIdentities

/-! ### Section 4.1: Distributionally robust transportation problem (eqs. (33)–(36)) -/

section TransportationProblem

/-- Feasible transportation flows `x : Fin m × Fin n → ℝ` matching supplies `a` and demands `b`. -/
def transportFlows {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : Set (Fin m × Fin n → ℝ) :=
  {x | (∀ k : Fin m, ∑ j : Fin n, x (k, j) = a k) ∧
    (∀ j : Fin n, ∑ k : Fin m, x (k, j) = b j) ∧
    (∀ p : Fin m × Fin n, 0 ≤ x p)}

theorem transportFlows_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    transportFlows a b =
      {x | (∀ k : Fin m, ∑ j : Fin n, x (k, j) = a k) ∧
        (∀ j : Fin n, ∑ k : Fin m, x (k, j) = b j) ∧
        (∀ p : Fin m × Fin n, 0 ≤ x p)} := by
  unfold transportFlows; rfl

@[simp]
theorem mem_transportFlows_iff {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {x : Fin m × Fin n → ℝ} :
    x ∈ transportFlows a b ↔
      (∀ k : Fin m, ∑ j : Fin n, x (k, j) = a k) ∧
      (∀ j : Fin n, ∑ k : Fin m, x (k, j) = b j) ∧
      (∀ p : Fin m × Fin n, 0 ≤ x p) := by
  rw [transportFlows_def, Set.mem_ofPred_eq]

/-- Minimum second-stage transportation cost `f(ξ, a, b) = inf_{x ∈ transportFlows a b} ξᵀ x`. -/
def transportCost {m n : ℕ} (ξ : Fin m × Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  sInf ((fun x : Fin m × Fin n → ℝ ↦ ξ ⬝ᵥ x) '' transportFlows a b)

theorem transportCost_def {m n : ℕ} (ξ : Fin m × Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) :
    transportCost ξ a b =
      sInf ((fun x : Fin m × Fin n → ℝ ↦ ξ ⬝ᵥ x) '' transportFlows a b) := by
  unfold transportCost; rfl

/-- Rectangular uncertainty support `Ξ = {ξ ∈ ℝ^{m×n} | 0 ≤ ξ ≤ d}` in Section 4.1. -/
def rectSupport {m n : ℕ} (d : Fin m × Fin n → ℝ) : Set (Fin m × Fin n → ℝ) :=
  {ξ | ∀ p : Fin m × Fin n, 0 ≤ ξ p ∧ ξ p ≤ d p}

theorem rectSupport_def {m n : ℕ} (d : Fin m × Fin n → ℝ) :
    rectSupport d = {ξ | ∀ p : Fin m × Fin n, 0 ≤ ξ p ∧ ξ p ≤ d p} := by
  unfold rectSupport; rfl

@[simp]
theorem mem_rectSupport_iff {m n : ℕ} {d ξ : Fin m × Fin n → ℝ} :
    ξ ∈ rectSupport d ↔ ∀ p : Fin m × Fin n, 0 ≤ ξ p ∧ ξ p ≤ d p := by
  rw [rectSupport_def, Set.mem_ofPred_eq]

/-- Nonemptiness of `transportFlows a b` for balanced nonnegative supplies and demands. -/
theorem transportFlows_nonempty {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ j, 0 ≤ b j) (hbal : ∑ k, a k = ∑ j, b j) :
    (transportFlows a b).Nonempty := by
  by_cases hS : ∑ k, a k = 0
  · refine ⟨0, ?_, ?_, fun _ ↦ le_rfl⟩
    · intro k
      have hak : a k = 0 := le_antisymm
        (by
          have := Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ k)
          linarith)
        (ha k)
      simp [hak]
    · intro j
      have hbj : b j = 0 := le_antisymm
        (by
          have := Finset.single_le_sum (fun i _ ↦ hb i) (Finset.mem_univ j)
          linarith)
        (hb j)
      simp [hbj]
  · have hS_pos : 0 < ∑ k, a k :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ ha k) (Ne.symm hS)
    refine ⟨fun p ↦ a p.1 * b p.2 / ∑ k, a k, ?_, ?_, fun p ↦ ?_⟩
    · intro k
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← hbal]
      exact mul_div_cancel_right₀ (a k) hS
    · intro j
      simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      exact mul_div_cancel_left₀ (b j) hS
    · exact div_nonneg (mul_nonneg (ha p.1) (hb p.2)) hS_pos.le

/-- `transportFlows a b` is convex. -/
theorem transportFlows_convex {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Convex ℝ (transportFlows a b) := by
  rintro x₁ hx₁ x₂ hx₂ u v hu hv huv
  rw [mem_transportFlows_iff] at hx₁ hx₂ ⊢
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun p ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx₁.1 k, hx₂.1 k]
    rw [← add_mul, huv, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx₁.2.1 j, hx₂.2.1 j]
    rw [← add_mul, huv, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx₁.2.2 p, hx₂.2.2 p]

/-- `transportFlows a b` is compact (closed and bounded in finite dimension). -/
theorem transportFlows_isCompact {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    IsCompact (transportFlows a b) := by
  have hclosed : IsClosed (transportFlows a b) := by
    have heq : transportFlows a b =
        (⋂ k : Fin m, {x : Fin m × Fin n → ℝ | ∑ j : Fin n, x (k, j) = a k}) ∩
        (⋂ j : Fin n, {x : Fin m × Fin n → ℝ | ∑ k : Fin m, x (k, j) = b j}) ∩
        (⋂ p : Fin m × Fin n, {x : Fin m × Fin n → ℝ | 0 ≤ x p}) := by
      ext x
      simp [mem_transportFlows_iff, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun k ↦ isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p))
  have hsub : transportFlows a b ⊆
      Set.pi Set.univ fun p : Fin m × Fin n ↦ Set.Icc (0 : ℝ) (max (a p.1) 0) := by
    intro x hx p _
    rw [mem_transportFlows_iff] at hx
    refine ⟨hx.2.2 p, (le_trans ?_ (le_max_left (a p.1) 0))⟩
    calc x p
        = x (p.1, p.2) := rfl
      _ ≤ ∑ j : Fin n, x (p.1, j) :=
          Finset.single_le_sum (fun j _ ↦ hx.2.2 (p.1, j)) (Finset.mem_univ p.2)
      _ = a p.1 := hx.1 p.1
  exact (isCompact_univ_pi fun p ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- `transportCost` is attained on `transportFlows a b` whenever supplies and demands are
nonnegative and balanced. -/
theorem exists_transportFlows_eq_cost {m n : ℕ} (ξ : Fin m × Fin n → ℝ)
    {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ j, 0 ≤ b j) (hbal : ∑ k, a k = ∑ j, b j) :
    ∃ x ∈ transportFlows a b, ξ ⬝ᵥ x = transportCost ξ a b := by
  have hne := transportFlows_nonempty ha hb hbal
  have hcomp := transportFlows_isCompact a b
  have hcont : Continuous (fun x : Fin m × Fin n → ℝ ↦ ξ ⬝ᵥ x) := by
    have : (fun x : Fin m × Fin n → ℝ ↦ ξ ⬝ᵥ x) = fun x ↦ ∑ p, ξ p * x p := rfl
    rw [this]; fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨x₀, hx₀_mem, le_antisymm ?_ ?_⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx₀_min hx
  · exact csInf_le ⟨ξ ⬝ᵥ x₀, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hx₀_min hx⟩ ⟨x₀, hx₀_mem, rfl⟩

/-- `transportCost ξ a b ≤ ξ ⬝ᵥ x` for every feasible flow `x ∈ transportFlows a b`. -/
theorem transportCost_le_dotProduct {m n : ℕ} (ξ : Fin m × Fin n → ℝ)
    {a : Fin m → ℝ} {b : Fin n → ℝ} {x : Fin m × Fin n → ℝ}
    (hx : x ∈ transportFlows a b) :
    transportCost ξ a b ≤ ξ ⬝ᵥ x := by
  have hcomp := transportFlows_isCompact a b
  have hcont : Continuous (fun y : Fin m × Fin n → ℝ ↦ ξ ⬝ᵥ y) := by
    have : (fun y : Fin m × Fin n → ℝ ↦ ξ ⬝ᵥ y) = fun y ↦ ∑ p, ξ p * y p := rfl
    rw [this]; fun_prop
  obtain ⟨x₀, _, hx₀_min⟩ := hcomp.exists_isMinOn ⟨x, hx⟩ hcont.continuousOn
  exact csInf_le ⟨ξ ⬝ᵥ x₀, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hx₀_min hy⟩ ⟨x, hx, rfl⟩

/-- **Assumption `(A1)` verification for Section 4.1 (`Manuscript.tex:627`)**:
for balanced nonnegative `(a, b)`, `ξ ↦ z - f(ξ, a, b)` is convex and continuous on `ℝ^{m×n}`,
and `(a, b, z) ↦ z - f(ξ, a, b)` is concave on the balanced nonnegative domain
`{(a, b, z) | a ≥ 0, b ≥ 0, ∑ a = ∑ b}`. -/
theorem transport_constraint_A1 {m n : ℕ} :
    (∀ (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ),
      (∀ k, 0 ≤ a k) → (∀ j, 0 ≤ b j) → ∑ k, a k = ∑ j, b j →
      ConvexOn ℝ Set.univ (fun ξ ↦ z - transportCost ξ a b) ∧
      Continuous (fun ξ ↦ z - transportCost ξ a b)) ∧
    (∀ (ξ : Fin m × Fin n → ℝ),
      ConcaveOn ℝ
        {p : (Fin m → ℝ) × (Fin n → ℝ) × ℝ |
          (∀ k, 0 ≤ p.1 k) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ ∑ k, p.1 k = ∑ j, p.2.1 j}
        (fun p ↦ p.2.2 - transportCost ξ p.1 p.2.1)) := by
  constructor
  · intro a b z ha hb hbal
    have hconv : ConvexOn ℝ Set.univ (fun ξ ↦ z - transportCost ξ a b) := by
      refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ u v hu hv huv ↦ ?_⟩
      obtain ⟨x₀, hx₀, hcost⟩ :=
        exists_transportFlows_eq_cost (u • ξ₁ + v • ξ₂) ha hb hbal
      have h1 := transportCost_le_dotProduct ξ₁ hx₀
      have h2 := transportCost_le_dotProduct ξ₂ hx₀
      have hlin : (u • ξ₁ + v • ξ₂) ⬝ᵥ x₀ = u * (ξ₁ ⬝ᵥ x₀) + v * (ξ₂ ⬝ᵥ x₀) := by
        simp [add_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul]
      have hz : u * z + v * z = z := by rw [← add_mul, huv, one_mul]
      nlinarith
    have hcont : Continuous (fun ξ ↦ z - transportCost ξ a b) := by
      let C : NNReal := ⟨∑ k, a k, Finset.sum_nonneg fun k _ ↦ ha k⟩
      have hlip : LipschitzWith C (fun ξ : Fin m × Fin n → ℝ ↦ transportCost ξ a b) := by
        refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
        rw [Real.dist_eq, abs_le]
        have hstep : ∀ η₁ η₂ : Fin m × Fin n → ℝ,
            transportCost η₁ a b - transportCost η₂ a b ≤
              (∑ k, a k) * dist η₁ η₂ := by
          intro η₁ η₂
          obtain ⟨x₂, hx₂, hcost₂⟩ := exists_transportFlows_eq_cost η₂ ha hb hbal
          have hle₁ := transportCost_le_dotProduct η₁ hx₂
          rw [mem_transportFlows_iff] at hx₂
          have hdiff : η₁ ⬝ᵥ x₂ - η₂ ⬝ᵥ x₂ ≤ (∑ k, a k) * dist η₁ η₂ := by
            calc η₁ ⬝ᵥ x₂ - η₂ ⬝ᵥ x₂
                = ∑ p : Fin m × Fin n, (η₁ p - η₂ p) * x₂ p := by
                  simp [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
              _ ≤ ∑ p : Fin m × Fin n, dist η₁ η₂ * x₂ p := by
                  refine Finset.sum_le_sum fun p _ ↦
                    mul_le_mul_of_nonneg_right ?_ (hx₂.2.2 p)
                  calc η₁ p - η₂ p ≤ |η₁ p - η₂ p| := le_abs_self _
                    _ = dist (η₁ p) (η₂ p) := (Real.dist_eq _ _).symm
                    _ ≤ dist η₁ η₂ := dist_le_pi_dist η₁ η₂ p
              _ = dist η₁ η₂ * ∑ p : Fin m × Fin n, x₂ p := (Finset.mul_sum _ _ _).symm
              _ = dist η₁ η₂ * ∑ k : Fin m, ∑ j : Fin n, x₂ (k, j) := by
                  rw [Fintype.sum_prod_type]
              _ = dist η₁ η₂ * ∑ k : Fin m, a k := by simp [hx₂.1]
              _ = (∑ k, a k) * dist η₁ η₂ := mul_comm _ _
          linarith
        refine ⟨?_, hstep ξ₁ ξ₂⟩
        have hsym := hstep ξ₂ ξ₁
        rw [dist_comm] at hsym
        have hC : (C : ℝ) = ∑ k, a k := rfl
        rw [hC]
        linarith
      exact continuous_const.sub hlip.continuous
    exact ⟨hconv, hcont⟩
  · intro ξ
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁, z₁⟩ ⟨ha₁, hb₁, hbal₁⟩ ⟨a₂, b₂, z₂⟩ ⟨ha₂, hb₂, hbal₂⟩ u v hu hv huv
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨fun k ↦ by nlinarith [ha₁ k, ha₂ k], fun j ↦ by nlinarith [hb₁ j, hb₂ j], ?_⟩
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hbal₁, hbal₂]
    · rintro ⟨a₁, b₁, z₁⟩ ⟨ha₁, hb₁, hbal₁⟩ ⟨a₂, b₂, z₂⟩ ⟨ha₂, hb₂, hbal₂⟩ u v hu hv huv
      obtain ⟨x₁, hx₁, hcost₁⟩ := exists_transportFlows_eq_cost ξ ha₁ hb₁ hbal₁
      obtain ⟨x₂, hx₂, hcost₂⟩ := exists_transportFlows_eq_cost ξ ha₂ hb₂ hbal₂
      have hxcomb : u • x₁ + v • x₂ ∈ transportFlows (u • a₁ + v • a₂) (u • b₁ + v • b₂) := by
        rw [mem_transportFlows_iff] at hx₁ hx₂ ⊢
        refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun p ↦ ?_⟩
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx₁.1 k, hx₂.1 k]
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx₁.2.1 j, hx₂.2.1 j]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hx₁.2.2 p, hx₂.2.2 p]
      have hle := transportCost_le_dotProduct ξ hxcomb
      have hdot : ξ ⬝ᵥ (u • x₁ + v • x₂) = u * (ξ ⬝ᵥ x₁) + v * (ξ ⬝ᵥ x₂) := by
        simp [dotProduct_add, dotProduct_smul]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      dsimp only at hcost₁ hcost₂
      nlinarith

/-- Elementary box LP duality on the rectangle `rectSupport d = [0, d]` (`d ≥ 0`):
`∀ ξ ∈ [0, d], wᵀ ξ ≤ r` iff `∃ y ≥ 0, w ≤ y ∧ yᵀ d ≤ r`. -/
private lemma rectSupport_dual_iff {m n : ℕ} {d w : Fin m × Fin n → ℝ} {r : ℝ}
    (hd : ∀ p, 0 ≤ d p) :
    (∀ ξ ∈ rectSupport d, w ⬝ᵥ ξ ≤ r) ↔
      ∃ y : Fin m × Fin n → ℝ, (∀ p, 0 ≤ y p) ∧ (∀ p, w p ≤ y p) ∧ y ⬝ᵥ d ≤ r := by
  constructor
  · intro hall
    refine ⟨fun p ↦ max 0 (w p), fun p ↦ le_max_left _ _, fun p ↦ le_max_right _ _, ?_⟩
    let ξ₀ : Fin m × Fin n → ℝ := fun p ↦ if 0 ≤ w p then d p else 0
    have hξ₀ : ξ₀ ∈ rectSupport d := fun p ↦ by
      dsimp only [ξ₀]
      split_ifs
      · exact ⟨hd p, le_rfl⟩
      · exact ⟨le_rfl, hd p⟩
    have heq : (fun p ↦ max 0 (w p)) ⬝ᵥ d = w ⬝ᵥ ξ₀ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [ξ₀]
      split_ifs with h
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h), zero_mul, mul_zero]
    rw [heq]
    exact hall ξ₀ hξ₀
  · rintro ⟨y, hy0, hwy, hyd⟩ ξ hξ
    rw [mem_rectSupport_iff] at hξ
    have hle : w ⬝ᵥ ξ ≤ y ⬝ᵥ d := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      calc w p * ξ p ≤ y p * ξ p := mul_le_mul_of_nonneg_right (hwy p) (hξ p).1
        _ ≤ y p * d p := mul_le_mul_of_nonneg_left (hξ p).2 (hy0 p)
    exact hle.trans hyd

/-- Feasibility predicate for the DRW linear program (34b)–(34g) of Section 4.1. -/
def IsDRWTransportFeasible {m n N : ℕ} (d : Fin m × Fin n → ℝ)
    (ζ : Fin N → Fin m × Fin n → ℝ) (δ ε L_low L_high : ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ)
    (x y v : Fin N → Fin m × Fin n → ℝ) (q : Fin N → ℝ) (α : ℝ) : Prop :=
  (∀ i : Fin N, ∀ p : Fin m × Fin n, δ * |v i p| + (N : ℝ)⁻¹ * ∑ j : Fin N, q j ≤ ε * α) ∧
  (∀ i : Fin N, y i ⬝ᵥ d - z + α - v i ⬝ᵥ ζ i - q i ≤ 0) ∧
  (∀ i : Fin N, ∀ p : Fin m × Fin n, v i p + x i p ≤ y i p) ∧
  (∀ i : Fin N, x i ∈ transportFlows a b) ∧
  (∑ k : Fin m, a k = ∑ j : Fin n, b j ∧ L_low ≤ ∑ j : Fin n, b j) ∧
  (∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) ∧ (∀ j : Fin n, 0 ≤ b j) ∧
  (∀ i : Fin N, ∀ p : Fin m × Fin n, 0 ≤ y i p) ∧
  (∀ i : Fin N, 0 ≤ q i) ∧ 0 < α

theorem isDRWTransportFeasible_def {m n N : ℕ} (d : Fin m × Fin n → ℝ)
    (ζ : Fin N → Fin m × Fin n → ℝ) (δ ε L_low L_high : ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ)
    (x y v : Fin N → Fin m × Fin n → ℝ) (q : Fin N → ℝ) (α : ℝ) :
    IsDRWTransportFeasible d ζ δ ε L_low L_high a b z x y v q α ↔
      (∀ i : Fin N, ∀ p : Fin m × Fin n, δ * |v i p| + (N : ℝ)⁻¹ * ∑ j : Fin N, q j ≤ ε * α) ∧
      (∀ i : Fin N, y i ⬝ᵥ d - z + α - v i ⬝ᵥ ζ i - q i ≤ 0) ∧
      (∀ i : Fin N, ∀ p : Fin m × Fin n, v i p + x i p ≤ y i p) ∧
      (∀ i : Fin N, x i ∈ transportFlows a b) ∧
      (∑ k : Fin m, a k = ∑ j : Fin n, b j ∧ L_low ≤ ∑ j : Fin n, b j) ∧
      (∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) ∧ (∀ j : Fin n, 0 ≤ b j) ∧
      (∀ i : Fin N, ∀ p : Fin m × Fin n, 0 ≤ y i p) ∧
      (∀ i : Fin N, 0 ≤ q i) ∧ 0 < α := by
  unfold IsDRWTransportFeasible; rfl

/-- **Section 4.1 DRW Reformulation (eqs. (33)–(34), `Manuscript.tex:629–643`)**:
under `L₁`-Wasserstein ambiguity on the box support `Ξ = [0, d]` (`d ≥ 0`, `δ > 0`, `m, n ≥ 1`),
for any balanced first-stage decision `(a, b, z)` satisfying (33c)–(33d), `(a, b, z)` is feasible
for the Theorem 2 CVaR approximation `Z_C2_tilde` of (33) if and only if there exist second-stage
flows `x^i`, box duals `y^i`, Wasserstein duals `v_i`, slacks `q_i`, and scale `α > 0` satisfying
the linear program (34b)–(34g). -/
theorem drw_transport_eq_Z_C2_tilde {m n N : ℕ} [NeZero m] [NeZero n]
    (d : Fin m × Fin n → ℝ) (hd : ∀ p, 0 ≤ d p)
    (ζ : Fin N → Fin m × Fin n → ℝ) {δ ε L_low L_high : ℝ} (hδ : 0 < δ)
    {a : Fin m → ℝ} {b : Fin n → ℝ} {z : ℝ}
    (hbal : ∑ k : Fin m, a k = ∑ j : Fin n, b j) (hlow : L_low ≤ ∑ j : Fin n, b j)
    (ha : ∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) (hb : ∀ j : Fin n, 0 ≤ b j) :
    let e : PiLp 1 (fun _ : Fin (m * n) ↦ ℝ) ≃ₗ[ℝ] (Fin (m * n) → ℝ) :=
      WithLp.linearEquiv 1 ℝ (Fin (m * n) → ℝ)
    let Ξ : Set (Fin (m * n) → ℝ) := (fun ξ ↦ ξ ∘ finProdFinEquiv.symm) '' rectSupport d
    let ζ' : Fin N → Fin (m * n) → ℝ := fun i ↦ ζ i ∘ finProdFinEquiv.symm
    let f : Fin 1 → (Fin 1 → ℝ) → (Fin (m * n) → ℝ) → ℝ :=
      fun _ _ ξ ↦ z - transportCost (ξ ∘ finProdFinEquiv) a b
    (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Z_C2_tilde e Ξ ζ' δ f ε ↔
      ∃ x y v q α, IsDRWTransportFeasible d ζ δ ε L_low L_high a b z x y v q α := by
  dsimp only
  let e : PiLp 1 (fun _ : Fin (m * n) ↦ ℝ) ≃ₗ[ℝ] (Fin (m * n) → ℝ) :=
    WithLp.linearEquiv 1 ℝ (Fin (m * n) → ℝ)
  let Ξ : Set (Fin (m * n) → ℝ) := (fun ξ ↦ ξ ∘ finProdFinEquiv.symm) '' rectSupport d
  let ζ' : Fin N → Fin (m * n) → ℝ := fun i ↦ ζ i ∘ finProdFinEquiv.symm
  let f : Fin 1 → (Fin 1 → ℝ) → (Fin (m * n) → ℝ) → ℝ :=
    fun _ _ ξ ↦ z - transportCost (ξ ∘ finProdFinEquiv) a b
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).1
  have hX_ne := transportFlows_nonempty ha0 hb hbal
  have hX_comp := transportFlows_isCompact a b
  have hX_conv := transportFlows_convex a b
  have hdot_eq : ∀ (u w : Fin m × Fin n → ℝ),
      (u ∘ finProdFinEquiv.symm) ⬝ᵥ (w ∘ finProdFinEquiv.symm) = u ⬝ᵥ w := by
    intro u w
    exact Equiv.sum_comp finProdFinEquiv.symm (fun p ↦ u p * w p)
  have hminimax : ∀ (vi : Fin m × Fin n → ℝ) (c : ℝ),
      (∀ ξ ∈ rectSupport d, vi ⬝ᵥ ξ + transportCost ξ a b ≤ c) ↔
        ∃ xi ∈ transportFlows a b, ∃ yi : Fin m × Fin n → ℝ,
          (∀ p, 0 ≤ yi p) ∧ (∀ p, vi p + xi p ≤ yi p) ∧ yi ⬝ᵥ d ≤ c := by
    intro vi c
    have hstep1 : (∀ ξ ∈ rectSupport d, vi ⬝ᵥ ξ + transportCost ξ a b ≤ c) ↔
        (∀ ξ ∈ rectSupport d, ∃ xi ∈ transportFlows a b, (vi + xi) ⬝ᵥ ξ ≤ c) := by
      constructor
      · intro hall ξ hξ
        obtain ⟨xi, hxi, hcost⟩ := exists_transportFlows_eq_cost ξ ha0 hb hbal
        refine ⟨xi, hxi, ?_⟩
        rw [add_dotProduct, dotProduct_comm xi ξ, hcost]
        exact hall ξ hξ
      · intro hall ξ hξ
        obtain ⟨xi, hxi, hle⟩ := hall ξ hξ
        have hcost := transportCost_le_dotProduct ξ hxi
        rw [add_dotProduct, dotProduct_comm xi ξ] at hle
        linarith
    have hstep2 : (∀ ξ ∈ rectSupport d, ∃ xi ∈ transportFlows a b, (vi + xi) ⬝ᵥ ξ ≤ c) ↔
        (∃ xi ∈ transportFlows a b, ∀ ξ ∈ rectSupport d, (vi + xi) ⬝ᵥ ξ ≤ c) := by
      refine Optimization.forall_exists_le_iff_exists_forall_le_kneser
        hX_ne hX_comp hX_conv ?_ ?_ ?_
      · intro ξ _
        refine ⟨hX_conv, fun x₁ _ x₂ _ u v hu hv huv ↦ ?_⟩
        simp only [smul_eq_mul, add_dotProduct, smul_dotProduct]
        have hv1 : u * (vi ⬝ᵥ ξ) + v * (vi ⬝ᵥ ξ) = vi ⬝ᵥ ξ := by rw [← add_mul, huv, one_mul]
        linarith
      · intro ξ _
        have hcont : Continuous (fun x : Fin m × Fin n → ℝ ↦ (vi + x) ⬝ᵥ ξ) := by
          have : (fun x : Fin m × Fin n → ℝ ↦ (vi + x) ⬝ᵥ ξ) =
              fun x ↦ ∑ p, (vi p + x p) * ξ p := rfl
          rw [this]; fun_prop
        exact hcont.lowerSemicontinuous.lowerSemicontinuousOn _
      · intro k ξs w hξs hw hsum
        refine ⟨fun p ↦ ∑ j : Fin k, w j * ξs j p, fun p ↦ ?_, fun x _ ↦ ?_⟩
        · refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) ((hξs j p).1), ?_⟩
          calc ∑ j : Fin k, w j * ξs j p
              ≤ ∑ j : Fin k, w j * d p :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hξs j p).2 (hw j)
            _ = (∑ j : Fin k, w j) * d p := (Finset.sum_mul _ _ _).symm
            _ = d p := by rw [hsum, one_mul]
        · have heq : ∑ j : Fin k, w j * ((vi + x) ⬝ᵥ ξs j) =
              (vi + x) ⬝ᵥ (fun p ↦ ∑ j : Fin k, w j * ξs j p) := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          exact heq.le
    rw [hstep1, hstep2]
    constructor
    · rintro ⟨xi, hxi, hall⟩
      obtain ⟨yi, hy0, hwy, hyd⟩ := (rectSupport_dual_iff hd).mp hall
      exact ⟨xi, hxi, yi, hy0, hwy, hyd⟩
    · rintro ⟨xi, hxi, yi, hy0, hwy, hyd⟩
      exact ⟨xi, hxi, (rectSupport_dual_iff hd).mpr ⟨yi, hy0, hwy, hyd⟩⟩
  rw [mem_Z_C2_tilde_iff]
  constructor
  · rintro ⟨v', q', α', hfeas⟩
    rw [isZC2TildeFeasible_iff] at hfeas
    obtain ⟨hnorm, hGf, hα, hq⟩ := hfeas
    let v : Fin N → Fin m × Fin n → ℝ := fun i ↦ v' i 0 ∘ finProdFinEquiv
    let q : Fin N → ℝ := fun i ↦ q' i 0
    let α : ℝ := α' 0
    have hbound : ∀ i : Fin N, ∀ p : Fin m × Fin n,
        δ * |v i p| + (N : ℝ)⁻¹ * ∑ j : Fin N, q j ≤ ε * α := by
      intro i p
      have hi := hnorm i 0
      have hdiv : dualNorm e (v' i 0) ≤ (ε * α - (N : ℝ)⁻¹ * ∑ j : Fin N, q j) / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      have hp := ((dualNorm_l1_le_iff (v' i 0) _).mp hdiv).2 (finProdFinEquiv p)
      rw [le_div_iff₀ hδ] at hp
      have hvp : v i p = v' i 0 (finProdFinEquiv p) := rfl
      rw [hvp]
      linarith
    have hxy : ∀ i : Fin N, ∃ xi ∈ transportFlows a b, ∃ yi : Fin m × Fin n → ℝ,
        (∀ p, 0 ≤ yi p) ∧ (∀ p, v i p + xi p ≤ yi p) ∧
          yi ⬝ᵥ d - z + α - v i ⬝ᵥ ζ i - q i ≤ 0 := by
      intro i
      have hG := G_f_add_coe_le_zero_iff.mp (hGf i 0)
      have hall : ∀ ξ ∈ rectSupport d,
          v i ⬝ᵥ ξ + transportCost ξ a b ≤ z - α + v i ⬝ᵥ ζ i + q i := by
        intro ξ hξ
        have hpt := hG (ξ ∘ finProdFinEquiv.symm) ⟨ξ, hξ, rfl⟩
        have hv' : v' i 0 = v i ∘ finProdFinEquiv.symm := by
          funext r
          exact (congrArg (v' i 0) (Equiv.apply_symm_apply finProdFinEquiv r)).symm
        have hvξ : v' i 0 ⬝ᵥ (ξ ∘ finProdFinEquiv.symm) = v i ⬝ᵥ ξ := by
          rw [hv', hdot_eq]
        have hvζ : v' i 0 ⬝ᵥ ζ' i = v i ⬝ᵥ ζ i := by
          rw [hv', hdot_eq]
        have hcomp : (ξ ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = ξ := by
          funext p; exact congrArg ξ (Equiv.symm_apply_apply finProdFinEquiv p)
        rw [hvξ, hvζ, hcomp] at hpt
        linarith
      obtain ⟨xi, hxi, yi, hy0, hwy, hyd⟩ := (hminimax (v i) _).mp hall
      exact ⟨xi, hxi, yi, hy0, hwy, by linarith⟩
    choose x hx y hy0 hwy hyd using hxy
    exact ⟨x, y, v, q, α, isDRWTransportFeasible_def .. |>.mpr
      ⟨hbound, hyd, hwy, hx, ⟨hbal, hlow⟩, ha, hb, hy0, fun i ↦ hq i 0, hα 0⟩⟩
  · rintro ⟨x, y, v, q, α, hfeas⟩
    rw [isDRWTransportFeasible_def] at hfeas
    obtain ⟨hbound, hyd, hwy, hx, _, _, _, hy0, hq, hα⟩ := hfeas
    refine ⟨fun i _ ↦ v i ∘ finProdFinEquiv.symm, fun i _ ↦ q i, fun _ ↦ α, ?_⟩
    rw [isZC2TildeFeasible_iff]
    refine ⟨?_, ?_, fun _ ↦ hα, fun i _ ↦ hq i⟩
    · intro i t
      fin_cases t
      have h0 : 0 ≤ (ε * α - (N : ℝ)⁻¹ * ∑ j : Fin N, q j) / δ := by
        have hp0 := hbound i (⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩)
        have habs : 0 ≤ δ * |v i (⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩)| :=
          mul_nonneg hδ.le (abs_nonneg _)
        exact div_nonneg (by linarith) hδ.le
      have hdnorm : dualNorm e (v i ∘ finProdFinEquiv.symm) ≤
          (ε * α - (N : ℝ)⁻¹ * ∑ j : Fin N, q j) / δ := by
        refine (dualNorm_l1_le_iff _ _).mpr ⟨h0, fun r ↦ ?_⟩
        rw [le_div_iff₀ hδ]
        have hp := hbound i (finProdFinEquiv.symm r)
        change |v i (finProdFinEquiv.symm r)| * δ ≤ _
        linarith
      rw [le_div_iff₀ hδ] at hdnorm
      linarith
    · intro i t
      fin_cases t
      rw [G_f_add_coe_le_zero_iff]
      rintro _ ⟨ξ, hξ, rfl⟩
      have hall := (hminimax (v i) (z - α + v i ⬝ᵥ ζ i + q i)).mpr
        ⟨x i, hx i, y i, hy0 i, hwy i, by linarith [hyd i]⟩
      have hpt := hall ξ hξ
      have hcomp : (ξ ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = ξ := by
        funext p; exact congrArg ξ (Equiv.symm_apply_apply finProdFinEquiv p)
      dsimp only
      rw [hdot_eq, hdot_eq, hcomp]
      linarith

/-- Feasibility predicate for the SAA model (35b)–(35d) of Section 4.1. -/
def IsSAATransportFeasible {m n N : ℕ} (ζ : Fin N → Fin m × Fin n → ℝ)
    (ε L_low L_high : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ) : Prop :=
  1 - ε ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (if 0 ≤ z - transportCost (ζ i) a b then (1 : ℝ) else 0) ∧
  (∑ k : Fin m, a k = ∑ j : Fin n, b j ∧ L_low ≤ ∑ j : Fin n, b j) ∧
  (∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) ∧ (∀ j : Fin n, 0 ≤ b j)

theorem isSAATransportFeasible_def {m n N : ℕ} (ζ : Fin N → Fin m × Fin n → ℝ)
    (ε L_low L_high : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ) :
    IsSAATransportFeasible ζ ε L_low L_high a b z ↔
      1 - ε ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
        (if 0 ≤ z - transportCost (ζ i) a b then (1 : ℝ) else 0) ∧
      (∑ k : Fin m, a k = ∑ j : Fin n, b j ∧ L_low ≤ ∑ j : Fin n, b j) ∧
      (∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) ∧ (∀ j : Fin n, 0 ≤ b j) := by
  unfold IsSAATransportFeasible; rfl

/-- Feasibility predicate for the Big-M MILP reformulation (36b)–(36f) of Section 4.1. -/
def IsSAAMILPFeasible {m n N : ℕ} (ζ : Fin N → Fin m × Fin n → ℝ)
    (M : Fin N → ℝ) (ε L_low L_high : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ)
    (x : Fin N → Fin m × Fin n → ℝ) (s : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ z - ζ i ⬝ᵥ x i - M i * (s i - 1)) ∧
  1 - ε ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i ∧
  (∀ i : Fin N, x i ∈ transportFlows a b) ∧
  (∑ k : Fin m, a k = ∑ j : Fin n, b j ∧ L_low ≤ ∑ j : Fin n, b j) ∧
  (∀ i : Fin N, s i = 0 ∨ s i = 1) ∧
  (∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) ∧ (∀ j : Fin n, 0 ≤ b j)

theorem isSAAMILPFeasible_def {m n N : ℕ} (ζ : Fin N → Fin m × Fin n → ℝ)
    (M : Fin N → ℝ) (ε L_low L_high : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ)
    (x : Fin N → Fin m × Fin n → ℝ) (s : Fin N → ℝ) :
    IsSAAMILPFeasible ζ M ε L_low L_high a b z x s ↔
      (∀ i : Fin N, 0 ≤ z - ζ i ⬝ᵥ x i - M i * (s i - 1)) ∧
      1 - ε ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i ∧
      (∀ i : Fin N, x i ∈ transportFlows a b) ∧
      (∑ k : Fin m, a k = ∑ j : Fin n, b j ∧ L_low ≤ ∑ j : Fin n, b j) ∧
      (∀ i : Fin N, s i = 0 ∨ s i = 1) ∧
      (∀ k : Fin m, 0 ≤ a k ∧ a k ≤ L_high) ∧ (∀ j : Fin n, 0 ≤ b j) := by
  unfold IsSAAMILPFeasible; rfl

/-- **Section 4.1 SAA–MILP equivalence (eqs. (35)–(36), `Manuscript.tex:644–661`)**:
for any sufficiently large Big-M vector `M` satisfying `transportCost (ζ i) a b - z ≤ M i` for all
`i`, `(a, b, z)` is feasible for SAA (35) if and only if there exist scenario flows `x^i` and
binary indicators `s ∈ {0, 1}^N` feasible for the MILP (36). -/
theorem saa_transport_eq_milp {m n N : ℕ} (ζ : Fin N → Fin m × Fin n → ℝ)
    (M : Fin N → ℝ) (ε L_low L_high : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℝ)
    (hM : ∀ i : Fin N, transportCost (ζ i) a b - z ≤ M i) :
    IsSAATransportFeasible ζ ε L_low L_high a b z ↔
      ∃ x s, IsSAAMILPFeasible ζ M ε L_low L_high a b z x s := by
  constructor
  · intro h
    rw [isSAATransportFeasible_def] at h
    obtain ⟨hchance, ⟨hbal, hlow⟩, ha, hb⟩ := h
    have hex : ∀ i : Fin N, ∃ xi ∈ transportFlows a b, ζ i ⬝ᵥ xi = transportCost (ζ i) a b :=
      fun i ↦ exists_transportFlows_eq_cost (ζ i) (fun k ↦ (ha k).1) hb hbal
    choose x hx hcost using hex
    let s : Fin N → ℝ := fun i ↦ if 0 ≤ z - transportCost (ζ i) a b then 1 else 0
    refine ⟨x, s, isSAAMILPFeasible_def .. |>.mpr ⟨?_, hchance, hx, ⟨hbal, hlow⟩, ?_, ha, hb⟩⟩
    · intro i
      dsimp only [s]
      split_ifs with hi
      · rw [hcost i]; linarith
      · rw [hcost i]; linarith [hM i]
    · intro i
      dsimp only [s]
      split_ifs <;> simp
  · rintro ⟨x, s, h⟩
    rw [isSAAMILPFeasible_def] at h
    obtain ⟨hbigM, hsum, hx, ⟨hbal, hlow⟩, hbin, ha, hb⟩ := h
    rw [isSAATransportFeasible_def]
    refine ⟨?_, ⟨hbal, hlow⟩, ha, hb⟩
    refine hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N)))
    rcases hbin i with hs0 | hs1
    · rw [hs0]
      split_ifs <;> norm_num
    · have hle := transportCost_le_dotProduct (ζ i) (hx i)
      have hi := hbigM i
      rw [hs1] at hi ⊢
      have hge : 0 ≤ z - transportCost (ζ i) a b := by linarith
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hge hc]

end TransportationProblem

/-! ### Section 4.2, Example 2: Binary DRMKP (eqs. (38)–(39)) -/

section BinaryDRMKP

/-- `L₂`-norm linear equivalence `EuclideanSpace ℝ (Fin (T * n)) ≃ₗ[ℝ] (Fin (T * n) → ℝ)`
for the binary DRMKP ambiguity set in Example 2 (`Manuscript.tex:700–708`). -/
def drmkpEquiv (T n : ℕ) : EuclideanSpace ℝ (Fin (T * n)) ≃ₗ[ℝ] (Fin (T * n) → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin (T * n) → ℝ)

/-- Constraint matrix `A_t` for binary DRMKP (`f_t(x, ξ) = b_t - ξ_tᵀ x`) packing `T` knapsacks
and `n` items into `Fin (T * n)` via `finProdFinEquiv`. -/
def drmkpA (T n : ℕ) (t : Fin T) : Matrix (Fin (T * n)) (Fin n) ℝ :=
  Matrix.of fun k r ↦ if k = finProdFinEquiv (t, r) then -1 else 0

theorem drmkpA_mulVec_apply {T n : ℕ} (t : Fin T) (x : Fin n → ℝ) (k : Fin (T * n)) :
    (drmkpA T n t *ᵥ x) k =
      if (finProdFinEquiv.symm k).1 = t then -x (finProdFinEquiv.symm k).2 else 0 := by
  simp only [Matrix.mulVec, dotProduct, drmkpA, Matrix.of_apply]
  have hiff : ∀ r : Fin n, (k = finProdFinEquiv (t, r)) ↔
      (finProdFinEquiv.symm k).1 = t ∧ (finProdFinEquiv.symm k).2 = r := by
    intro r
    constructor
    · intro hk
      have := congrArg finProdFinEquiv.symm hk
      rw [Equiv.symm_apply_apply] at this
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · rintro ⟨h1, h2⟩
      have hpair : finProdFinEquiv.symm k = (t, r) := Prod.ext h1 h2
      simpa [hpair] using (Equiv.apply_symm_apply finProdFinEquiv k).symm
  split_ifs with ht
  · rw [Finset.sum_eq_single (finProdFinEquiv.symm k).2]
    · have hk : k = finProdFinEquiv (t, (finProdFinEquiv.symm k).2) :=
        (hiff _).mpr ⟨ht, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      ring
    · intro r _ hr
      have hk : k ≠ finProdFinEquiv (t, r) := fun h ↦ hr ((hiff r).mp h).2.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hk : k ≠ finProdFinEquiv (t, r) := fun h ↦ ht ((hiff r).mp h).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]

/-- Evaluation of the DRMKP affine constraint `f_t(x, ξ) = b_t - ξ_tᵀ x`. -/
theorem drmkpConstraint_apply {T n : ℕ} (b : Fin T → ℝ) (t : Fin T)
    (x : Fin n → ℝ) (ξ : Fin (T * n) → ℝ) :
    affineConstraint (drmkpA T n) 0 0 b t x ξ =
      b t - (fun r : Fin n ↦ ξ (finProdFinEquiv (t, r))) ⬝ᵥ x := by
  simp only [affineConstraint_apply, Pi.zero_apply, add_zero, zero_dotProduct]
  have hdot : (drmkpA T n t *ᵥ x) ⬝ᵥ ξ =
      -((fun r : Fin n ↦ ξ (finProdFinEquiv (t, r))) ⬝ᵥ x) := by
    simp only [dotProduct, drmkpA_mulVec_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [ht']
    · intro habs; exact absurd (Finset.mem_univ t) habs
  rw [hdot]; ring

/-- Dual `L₂` norm of `A_t x` equals the `L₂` norm of `x`. -/
theorem drmkpDualNorm_eq {T n : ℕ} (t : Fin T) (x : Fin n → ℝ) :
    dualNorm (drmkpEquiv T n) (drmkpA T n t *ᵥ x + 0) = ‖WithLp.toLp 2 x‖ := by
  rw [add_zero, drmkpEquiv, dualNorm_l2_eq]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [drmkpA_mulVec_apply]
  · intro t' _ ht'
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [drmkpA_mulVec_apply, ht']
  · intro habs; exact absurd (Finset.mem_univ t) habs

/-- Feasibility predicate for the binary DRMKP MISOCP (39b)–(39g) parameterized by scaling
upper-bound vector `M : Fin T → ℝ`. -/
def IsDRMKP39Feasible {T n N : ℕ} (ζ : Fin N → Fin (T * n) → ℝ) (b : Fin T → ℝ)
    (M : Fin T → ℝ) (δ ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (α : Fin T → ℝ) (y : Fin T → Fin n → ℝ) : Prop :=
  (∀ r : Fin n, x r = 0 ∨ x r = 1) ∧
  lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
  (∀ i : Fin N, ∀ t : Fin T,
    -α t * b t + y t ⬝ᵥ (fun r : Fin n ↦ ζ i (finProdFinEquiv (t, r))) + 1 - s i ≤ 0) ∧
  (∀ r : Fin n, ∀ t : Fin T,
    0 ≤ y t r ∧ y t r ≤ M t * x r ∧ α t - M t * (1 - x r) ≤ y t r ∧ y t r ≤ α t) ∧
  (∀ t : Fin T, ‖WithLp.toLp 2 (y t)‖ ≤ lam) ∧
  0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i)

theorem isDRMKP39Feasible_def {T n N : ℕ} (ζ : Fin N → Fin (T * n) → ℝ) (b : Fin T → ℝ)
    (M : Fin T → ℝ) (δ ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (α : Fin T → ℝ) (y : Fin T → Fin n → ℝ) :
    IsDRMKP39Feasible ζ b M δ ε x lam s α y ↔
      (∀ r : Fin n, x r = 0 ∨ x r = 1) ∧
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T,
        -α t * b t + y t ⬝ᵥ (fun r : Fin n ↦ ζ i (finProdFinEquiv (t, r))) + 1 - s i ≤ 0) ∧
      (∀ r : Fin n, ∀ t : Fin T,
        0 ≤ y t r ∧ y t r ≤ M t * x r ∧ α t - M t * (1 - x r) ≤ y t r ∧ y t r ≤ α t) ∧
      (∀ t : Fin T, ‖WithLp.toLp 2 (y t)‖ ≤ lam) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) := by
  unfold IsDRMKP39Feasible; rfl

/-- Feasible set `Z_DRMKP_39` of binary decisions `x ∈ {0, 1}^n` for MISOCP (39). -/
def Z_DRMKP_39 {T n N : ℕ} (ζ : Fin N → Fin (T * n) → ℝ) (b : Fin T → ℝ)
    (M : Fin T → ℝ) (δ ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ lam s α y, IsDRMKP39Feasible ζ b M δ ε x lam s α y}

theorem Z_DRMKP_39_def {T n N : ℕ} (ζ : Fin N → Fin (T * n) → ℝ) (b : Fin T → ℝ)
    (M : Fin T → ℝ) (δ ε : ℝ) :
    Z_DRMKP_39 ζ b M δ ε = {x | ∃ lam s α y, IsDRMKP39Feasible ζ b M δ ε x lam s α y} := by
  unfold Z_DRMKP_39; rfl

@[simp]
theorem mem_Z_DRMKP_39_iff {T n N : ℕ} {ζ : Fin N → Fin (T * n) → ℝ} {b : Fin T → ℝ}
    {M : Fin T → ℝ} {δ ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_DRMKP_39 ζ b M δ ε ↔ ∃ lam s α y, IsDRMKP39Feasible ζ b M δ ε x lam s α y := by
  rw [Z_DRMKP_39_def, Set.mem_ofPred_eq]

/-- For any nonzero binary vector `x ∈ {0, 1}^n \ {0}`, its Euclidean norm is at least `1`. -/
private lemma one_le_l2_norm_of_binary_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ r : Fin n, x r = 0 ∨ x r = 1) (hne : x ≠ 0) :
    1 ≤ ‖WithLp.toLp 2 x‖ := by
  have hex : ∃ r : Fin n, x r = 1 := by
    by_contra h
    push Not at h
    apply hne
    funext r
    exact (hx r).resolve_right (h r)
  obtain ⟨r₀, hr₀⟩ := hex
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  calc (1 : ℝ) ^ 2 = ‖x r₀‖ ^ 2 := by simp [hr₀]
    _ ≤ ∑ r : Fin n, ‖x r‖ ^ 2 :=
        Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖x r‖) (Finset.mem_univ r₀)

/-- **Example 2 (nonzero binary vectors, `Manuscript.tex:700–720`)**: for any nonzero binary
decision `x ∈ {0, 1}^n \ {0}` (`n ≥ 1`, `N ≥ 1`, `δ > 0`, `ε ≥ 0`), the MISOCP (39) with the
paper's bound `M_t = ε / δ` is exact for `Z_C2` of the binary DRMKP (38). -/
theorem example2_drmkp_misocp_nonzero_eq {T n N : ℕ} [NeZero N]
    (ζ : Fin N → Fin (T * n) → ℝ) (b : Fin T → ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    {x : Fin n → ℝ} (hx : ∀ r : Fin n, x r = 0 ∨ x r = 1) (hne : x ≠ 0) :
    x ∈ Z_DRMKP_39 ζ b (fun _ ↦ ε / δ) δ ε ↔
      x ∈ Z_C2 (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε := by
  have h1 : 1 ≤ ‖WithLp.toLp 2 x‖ := one_le_l2_norm_of_binary_ne_zero hx hne
  have hZ := example1_Z_C2_univ_eq (drmkpEquiv T n) ζ δ (drmkpA T n) 0 0 b ε
  have hmem : x ∈ Z_C2 (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε ↔
      ∃ lam s α, IsExample1Feasible (drmkpEquiv T n) ζ δ (drmkpA T n) 0 0 b ε x lam s α := by
    rw [hZ]
  rw [hmem]
  constructor
  · intro h39
    obtain ⟨lam, s, α, y, hfeas⟩ := mem_Z_DRMKP_39_iff.mp h39
    rw [isDRMKP39Feasible_def] at hfeas
    obtain ⟨_, h39c, h39d, h39e, h39f, hlam, hα, hs⟩ := hfeas
    have hy_eq : ∀ t r, y t r = α t * x r := fun t r ↦ by
      have he := h39e r t
      rcases hx r with hr | hr <;> rw [hr] at he ⊢ <;>
        linarith [he.1, he.2.1, he.2.2.1, he.2.2.2]
    refine ⟨lam, s, α, isExample1Feasible_iff.mpr ⟨h39c, fun i t ↦ ?_, fun t ↦ ?_, hlam, hα, hs⟩⟩
    · rw [drmkpConstraint_apply]
      have hdot : y t ⬝ᵥ (fun r ↦ ζ i (finProdFinEquiv (t, r))) =
          α t * ((fun r ↦ ζ i (finProdFinEquiv (t, r))) ⬝ᵥ x) := by
        simp only [dotProduct, hy_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      linarith [h39d i t]
    · simp only [Pi.zero_apply]
      rw [drmkpDualNorm_eq]
      have hy_vec : WithLp.toLp 2 (y t) = α t • WithLp.toLp 2 x := by
        ext r; exact hy_eq t r
      have hnorm_y : ‖WithLp.toLp 2 (y t)‖ = α t * ‖WithLp.toLp 2 x‖ := by
        rw [hy_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα t)]
      linarith [h39f t]
  · rintro ⟨lam, s, α, hfeas⟩
    have hαM : ∀ t : Fin T, α t ≤ ε / δ := fun t ↦ by
      have hdual : 1 ≤ dualNorm (drmkpEquiv T n) (drmkpA T n t *ᵥ x + 0) := by
        rw [drmkpDualNorm_eq]; exact h1
      have hbd := example1_upper_bound_nonzero (drmkpEquiv T n) ζ hδ (drmkpA T n) 0 0 b ε
        hfeas t (by norm_num : (0 : ℝ) < 1) hdual
      simpa using hbd.1.trans hbd.2
    let y : Fin T → Fin n → ℝ := fun t r ↦ α t * x r
    rw [isExample1Feasible_iff] at hfeas
    obtain ⟨h29a, h29b, h29c, hlam, hα, hs⟩ := hfeas
    refine ⟨lam, s, α, y, isDRMKP39Feasible_def .. |>.mpr
      ⟨hx, h29a, fun i t ↦ ?_, fun r t ↦ ?_, fun t ↦ ?_, hlam, hα, hs⟩⟩
    · have hi := h29b i t
      rw [drmkpConstraint_apply] at hi
      have hdot : y t ⬝ᵥ (fun r ↦ ζ i (finProdFinEquiv (t, r))) =
          α t * ((fun r ↦ ζ i (finProdFinEquiv (t, r))) ⬝ᵥ x) := by
        simp only [dotProduct, y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    · exact (mccormick_binary_iff (hx r) (hα t) (hαM t)).mpr rfl
    · have ht := h29c t
      simp only [Pi.zero_apply] at ht
      rw [drmkpDualNorm_eq] at ht
      have hy_vec : WithLp.toLp 2 (y t) = α t • WithLp.toLp 2 x := by ext r; rfl
      rw [hy_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα t)]
      linarith

/-- **Example 2 repaired for all `x ∈ {0, 1}^n` (including `x = 0`)**:
with `M_rep t = max (ε / δ) (1 / b t)` (`b t > 0`, `T ≥ 1`, `N ≥ 1`, `δ > 0`, `0 < ε < 1`),
the MISOCP feasible set `Z_DRMKP_39` equals `{0, 1}^n ∩ Z_C2` and is a sound inner approximation
of the binary DRMKP feasible set `{0, 1}^n ∩ Z_D`. -/
theorem example2_drmkp_misocp_repaired_eq {T n N : ℕ} [NeZero T] [NeZero N]
    (ζ : Fin N → Fin (T * n) → ℝ) (b : Fin T → ℝ) (hb : ∀ t : Fin T, 0 < b t)
    {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S : Set (Fin n → ℝ) := {x | ∀ r : Fin n, x r = 0 ∨ x r = 1}
    let M_rep : Fin T → ℝ := fun t ↦ max (ε / δ) (1 / b t)
    Z_DRMKP_39 ζ b M_rep δ ε =
      S ∩ Z_C2 (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε ∧
    S ∩ Z_C2 (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε ⊆
      S ∩ Z_D (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε := by
  dsimp only
  let S : Set (Fin n → ℝ) := {x | ∀ r : Fin n, x r = 0 ∨ x r = 1}
  let M_rep : Fin T → ℝ := fun t ↦ max (ε / δ) (1 / b t)
  have hsub : S ∩ Z_C2 (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε ⊆
      S ∩ Z_D (drmkpEquiv T n) Set.univ ζ δ (affineConstraint (drmkpA T n) 0 0 b) ε := by
    intro x ⟨hxS, hxC2⟩
    refine ⟨hxS, ?_⟩
    have hf_conv : ∀ t x', ConvexOn ℝ Set.univ (affineConstraint (drmkpA T n) 0 0 b t x') :=
      fun t x' ↦ by
        refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ u v _ _ huv ↦ ?_⟩
        simp only [affineConstraint_apply, Pi.zero_apply, add_zero, zero_dotProduct,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hb1 : u * b t + v * b t = b t := by rw [← add_mul, huv, one_mul]
        linarith
    have hf_cont : ∀ t x', ContinuousOn (affineConstraint (drmkpA T n) 0 0 b t x') Set.univ :=
      fun t x' ↦ by
        have : affineConstraint (drmkpA T n) 0 0 b t x' =
            fun ξ ↦ (∑ k, (drmkpA T n t *ᵥ x') k * ξ k) + b t := by
          funext ξ; simp [affineConstraint_apply, dotProduct]
        rw [this]; exact (by fun_prop : Continuous _).continuousOn
    have hZ := Z_C_subset_Z_D (drmkpEquiv T n) Set.univ_nonempty isClosed_univ convex_univ ζ δ
      hf_conv hf_cont hε0
    have hP1 := proposition1_Z_C_eq_union (drmkpEquiv T n) Set.univ_nonempty isClosed_univ
      convex_univ (ζ := ζ) (fun _ ↦ Set.mem_univ _) hδ hf_conv hf_cont hε0 hε1
    exact hZ (hP1.symm ▸ Or.inr hxC2)
  refine ⟨?_, hsub⟩
  ext x
  have hZ1 := example1_Z_C2_univ_eq (drmkpEquiv T n) ζ δ (drmkpA T n) 0 0 b ε
  constructor
  · intro h39
    obtain ⟨lam, s, α, y, hfeas⟩ := mem_Z_DRMKP_39_iff.mp h39
    rw [isDRMKP39Feasible_def] at hfeas
    obtain ⟨hx, h39c, h39d, h39e, h39f, hlam, hα, hs⟩ := hfeas
    have hy_eq : ∀ t r, y t r = α t * x r := fun t r ↦ by
      have he := h39e r t
      rcases hx r with hr | hr <;> rw [hr] at he ⊢ <;>
        linarith [he.1, he.2.1, he.2.2.1, he.2.2.2]
    refine ⟨hx, ?_⟩
    rw [hZ1]
    refine ⟨lam, s, α, isExample1Feasible_iff.mpr ⟨h39c, fun i t ↦ ?_, fun t ↦ ?_, hlam, hα, hs⟩⟩
    · rw [drmkpConstraint_apply]
      have hdot : y t ⬝ᵥ (fun r ↦ ζ i (finProdFinEquiv (t, r))) =
          α t * ((fun r ↦ ζ i (finProdFinEquiv (t, r))) ⬝ᵥ x) := by
        simp only [dotProduct, hy_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      linarith [h39d i t]
    · simp only [Pi.zero_apply]
      rw [drmkpDualNorm_eq]
      have hy_vec : WithLp.toLp 2 (y t) = α t • WithLp.toLp 2 x := by
        ext r; exact hy_eq t r
      have hnorm_y : ‖WithLp.toLp 2 (y t)‖ = α t * ‖WithLp.toLp 2 x‖ := by
        rw [hy_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα t)]
      linarith [h39f t]
  · rintro ⟨hx, hxC2⟩
    by_cases hne : x = 0
    · subst hne
      refine ⟨0, 0, fun t ↦ 1 / b t, fun _ _ ↦ 0, isDRMKP39Feasible_def .. |>.mpr
        ⟨hx, ?_, fun i t ↦ ?_, fun r t ↦ ?_, fun t ↦ ?_, le_rfl,
          fun t ↦ div_nonneg zero_le_one (hb t).le, fun _ ↦ le_rfl⟩⟩
      · simp [hε0.le]
      · have hcancel : (1 / b t) * b t = 1 := div_mul_cancel₀ 1 (hb t).ne'
        simp only [Pi.zero_apply, sub_zero, neg_mul]
        have hdot0 : (fun _ : Fin n ↦ (0 : ℝ)) ⬝ᵥ (fun r ↦ ζ i (finProdFinEquiv (t, r))) = 0 := by
          simp [dotProduct]
        rw [hdot0]
        linarith
      · have hle : 1 / b t ≤ M_rep t := le_max_right _ _
        simp only [Pi.zero_apply, mul_zero, sub_zero, mul_one]
        exact ⟨le_rfl, le_rfl, by linarith, div_nonneg zero_le_one (hb t).le⟩
      · have h0 : WithLp.toLp 2 (fun _ : Fin n ↦ (0 : ℝ)) = 0 := by ext r; rfl
        rw [h0, norm_zero]
    · have h39 := (example2_drmkp_misocp_nonzero_eq ζ b hδ hx hne).mpr hxC2
      obtain ⟨lam, s, α, y, hfeas⟩ := mem_Z_DRMKP_39_iff.mp h39
      rw [isDRMKP39Feasible_def] at hfeas
      obtain ⟨_, h39c, h39d, h39e, h39f, hlam, hα, hs⟩ := hfeas
      refine ⟨lam, s, α, y, isDRMKP39Feasible_def .. |>.mpr
        ⟨hx, h39c, h39d, fun r t ↦ ?_, h39f, hlam, hα, hs⟩⟩
      have hMle : ε / δ ≤ M_rep t := le_max_left _ _
      have hr := h39e r t
      rcases hx r with h0 | h1
      · rw [h0] at hr ⊢
        exact ⟨hr.1, by linarith, by linarith, hr.2.2.2⟩
      · rw [h1] at hr ⊢
        exact ⟨hr.1, by linarith, by linarith, hr.2.2.2⟩

end BinaryDRMKP

/-! ### Non-degenerate joint witness for Section 4 -/

/-- Non-degenerate witness (`T = 2`, `n = 2`, `N = 2`, `δ = 1/10`, `ε = 1/4`) certifying both
the Section 4.1 transportation DRW/SAA-MILP models and the Section 4.2 binary DRMKP MISOCP
(including the `x = 0` and nonzero `x = ![1, 0]` decisions). -/
theorem section4_nondegenerate_witness :
    let ζ_tr : Fin 2 → Fin 2 × Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 2
    let d_tr : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3
    let a_tr : Fin 2 → ℝ := ![1, 1]
    let b_tr : Fin 2 → ℝ := ![1, 1]
    let ζ_kp : Fin 2 → Fin (2 * 2) → ℝ := fun i _ ↦ if i = 0 then 1 else 2
    let b_kp : Fin 2 → ℝ := ![4, 4]
    let M_rep : Fin 2 → ℝ := fun t ↦ max ((1 / 4 : ℝ) / (1 / 10)) (1 / b_kp t)
    (∃ x y v q α, IsDRWTransportFeasible d_tr ζ_tr (1 / 10) (1 / 4) 1 2 a_tr b_tr 10 x y v q α) ∧
    IsSAATransportFeasible ζ_tr (1 / 4) 1 2 a_tr b_tr 10 ∧
    (0 : Fin 2 → ℝ) ∈ Z_DRMKP_39 ζ_kp b_kp M_rep (1 / 10) (1 / 4) ∧
    (![1, 0] : Fin 2 → ℝ) ∈ Z_DRMKP_39 ζ_kp b_kp M_rep (1 / 10) (1 / 4) := by
  dsimp only
  let ζ_tr : Fin 2 → Fin 2 × Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 2
  let d_tr : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3
  let a_tr : Fin 2 → ℝ := ![1, 1]
  let b_tr : Fin 2 → ℝ := ![1, 1]
  let ζ_kp : Fin 2 → Fin (2 * 2) → ℝ := fun i _ ↦ if i = 0 then 1 else 2
  let b_kp : Fin 2 → ℝ := ![4, 4]
  let M_rep : Fin 2 → ℝ := fun t ↦ max ((1 / 4 : ℝ) / (1 / 10)) (1 / b_kp t)
  have hx_flow : (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0) ∈
      transportFlows a_tr b_tr := by
    rw [mem_transportFlows_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun p ↦ ?_⟩
    · fin_cases k <;> simp [a_tr]
    · fin_cases j <;> simp [b_tr]
    · split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ p ↦ if p.1 = p.2 then 1 else 0, fun _ p ↦ if p.1 = p.2 then 1 else 0,
      fun _ _ ↦ 0, fun _ ↦ 0, 1, isDRWTransportFeasible_def .. |>.mpr
        ⟨?_, ?_, ?_, fun _ ↦ hx_flow, ?_, ?_, ?_, ?_, fun _ ↦ le_rfl, zero_lt_one⟩⟩
    · intro _ _; norm_num
    · intro i
      have hyd : (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0) ⬝ᵥ d_tr = 6 := by
        simp [dotProduct, d_tr, Fintype.sum_prod_type]
        norm_num
      have hz0 : (fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ)) ⬝ᵥ ζ_tr i = 0 := by simp [dotProduct]
      change ((fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0) ⬝ᵥ d_tr) - 10 + 1 -
          ((fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ)) ⬝ᵥ ζ_tr i) - 0 ≤ 0
      rw [hyd, hz0]
      norm_num
    · intro _ _; simp
    · simp [Fin.sum_univ_two]
    · intro k; fin_cases k <;> simp
    · intro j; fin_cases j <;> simp
    · intro _ _; split_ifs <;> norm_num
  · rw [isSAATransportFeasible_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hle : ∀ i : Fin 2, 0 ≤ 10 - transportCost (ζ_tr i) a_tr b_tr := fun i ↦ by
        have hc := transportCost_le_dotProduct (ζ_tr i) hx_flow
        have hval : ζ_tr i ⬝ᵥ (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0) ≤ 4 := by
          rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
          · have hdot : ζ_tr 0 ⬝ᵥ (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0) =
                2 := by
              rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
              simp [ζ_tr]
              norm_num
            linarith
          · have hdot : ζ_tr 1 ⬝ᵥ (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0) =
                4 := by
              rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
              simp [ζ_tr]
              norm_num
            linarith
        linarith
      have hsum : ∑ i : Fin 2,
          (if 0 ≤ 10 - transportCost (ζ_tr i) a_tr b_tr then (1 : ℝ) else 0) = 2 := by
        rw [Fin.sum_univ_two, ite_eq_left_iff.mpr fun hc ↦ absurd (hle 0) hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd (hle 1) hc]
        norm_num
      change (1 : ℝ) - 1 / 4 ≤ (2 : ℝ)⁻¹ *
        ∑ i : Fin 2, (if 0 ≤ 10 - transportCost (ζ_tr i) a_tr b_tr then (1 : ℝ) else 0)
      rw [hsum]
      norm_num
    · simp [Fin.sum_univ_two]
    · intro k; fin_cases k <;> simp
    · intro j; fin_cases j <;> simp
  · refine ⟨0, 0, fun t ↦ 1 / b_kp t, fun _ _ ↦ 0, isDRMKP39Feasible_def .. |>.mpr
      ⟨fun _ ↦ Or.inl rfl, by norm_num, fun i t ↦ ?_, fun r t ↦ ?_, fun t ↦ ?_,
        le_rfl, fun t ↦ by fin_cases t <;> simp [b_kp], fun _ ↦ le_rfl⟩⟩
    · fin_cases t <;> simp [b_kp]
    · fin_cases t <;> simp [b_kp]
    · have h0 : WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext r; rfl
      rw [h0, norm_zero]
  · refine ⟨1 / 2, 0, fun _ ↦ 1 / 2, fun _ ↦ ![1 / 2, 0], isDRMKP39Feasible_def .. |>.mpr
      ⟨fun r ↦ by fin_cases r <;> simp, by norm_num, fun i t ↦ ?_, fun r t ↦ ?_, fun t ↦ ?_,
        by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩⟩
    · fin_cases i <;> fin_cases t <;>
        (simp [dotProduct, Fin.sum_univ_two]; norm_num)
    · fin_cases r <;> fin_cases t <;>
        (simp; norm_num)
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      rw [Real.sqrt_sq (abs_nonneg _), abs_of_nonneg (by norm_num)]

end Papers.arxiv_2103_04790

end
