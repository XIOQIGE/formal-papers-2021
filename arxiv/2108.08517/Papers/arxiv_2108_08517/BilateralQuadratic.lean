module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song and Yong Xia,
   "Polyak's convexity theorem, Yuan's lemma and S-lemma: extensions and applications",
   arXiv:2108.08517 (v1), https://arxiv.org/abs/2108.08517. Original paper copyright (c) 2021
   Mengmeng Song and Yong Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import Papers.arxiv_2108_08517.ExtendedSLemma

/-!
# Strong Duality for Homogeneous Quadratic Programs with Two Bilateral Constraints `(HQPB)`

Formalizes the `(HQPB)` formulation, Lagrangian dual reformulation, and strong duality theorem
in Section 4 (lines 820–842 and 926–942) of Mengmeng Song and Yong Xia, *"Polyak's convexity
theorem, Yuan's lemma and S-lemma: extensions and applications"* (`arXiv:2108.08517v1`):

1. **Primal, Semidefinite Dual, and Standard Lagrangian Dual of `(HQPB)`**:
   defines `hqpbFeasibleSet`, `hqpbDualFeasibleSet`, `hqpbDualObj`, `hqpbPrimalVal`,
   `hqpbDualVal`, `hqpbLagrangian`, and `hqpbLagrangeDualVal`, proving unconditional equivalence
   `hqpbLagrangeDualVal_eq_hqpbDualVal` between the standard Lagrangian dual and the semidefinite
   dual in `EReal` as well as pointwise weak duality `hqpbDualObj_le_of_mem` and `EReal` weak
   duality `hqpbDualVal_le_hqpbPrimalVal`.
2. **Unconditional `EReal` and Sharp `ℝ` Strong Duality**:
   in dimension $n \ge 3$, for symmetric $A_0, A_1, A_2 \in \mathcal{S}^n$ either admitting a
   positive definite linear combination or spanning a subspace of dimension $< 3$, with $m_1 < M_1$,
   $m_2 \le M_2$, and the two-branch Slater condition (handling both strict interval $m_2 < M_2$
   and bilateral equality $m_2 = M_2$), proves unconditional `EReal` strong duality
   `hqpbPrimalVal_eq_hqpbDualVal`, equivalence of primal boundedness below with dual feasibility
   `bddBelow_hqpbFeasibleSet_iff_dual_nonempty`, and sharp finite `ℝ` strong duality
   `hqpb_strong_duality_real`.
3. **Unbounded-Below Witness**:
   constructs an explicit `Fin 3` instance (`exists_hqpb_unbounded_below_fin_three`) satisfying
   every standing hypothesis of `(HQPB)` where the primal is unbounded below (`⊥`) and the dual
   feasible set is empty (`⊥`).

## Main declarations

- `hqpbFeasibleSet`, `hqpbFeasibleSet_def`, `mem_hqpbFeasibleSet_iff`, `hqpbDualFeasibleSet`,
  `hqpbDualFeasibleSet_def`, `mem_hqpbDualFeasibleSet_iff`, `hqpbDualObj`, `hqpbDualObj_def`,
  `hqpbDualObj_apply`, `hqpbPrimalVal`, `hqpbPrimalVal_def`, `hqpbDualVal`, `hqpbDualVal_def`,
  `hqpbLagrangian`, `hqpbLagrangian_def`, `hqpbLagrangian_apply`, `hqpbLagrangeDualVal`,
  `hqpbLagrangeDualVal_def`: primal, semidefinite-dual, and Lagrangian-dual definitions for
  `(HQPB)`.
- `hqpbLagrangeDualVal_eq_hqpbDualVal`, `hqpbDualObj_le_of_mem`, `hqpbDualVal_le_hqpbPrimalVal`,
  `hqpbFeasibleSet_nonempty`: Lagrangian-dual equivalence, weak duality, and Slater primal
  nonemptiness.
- `hqpbPrimalVal_eq_hqpbDualVal`, `bddBelow_hqpbFeasibleSet_iff_dual_nonempty`,
  `hqpb_strong_duality_real`: unconditional `EReal` strong duality, boundedness-below
  characterization, and finite `ℝ`-valued strong duality for `(HQPB)`.
- `exists_hqpb_unbounded_below_fin_three`: explicit `Fin 3` unbounded-below witness.

## Source correspondence

Section 4 of `SOC3.tex` (lines 820–842 and 926–942):
- Eq. (HQPB) and Eq. (22) (`SOC3.tex`, lines 822–840 and 926–937): `hqpbFeasibleSet`,
  `hqpbDualFeasibleSet`, `hqpbDualObj`, `hqpbPrimalVal`, `hqpbDualVal`, `hqpbLagrangian`,
  `hqpbLagrangeDualVal`, `hqpbLagrangeDualVal_eq_hqpbDualVal`.
- Theorem 4.5 (`SOC3.tex`, lines 939–941): `hqpbPrimalVal_eq_hqpbDualVal`,
  `bddBelow_hqpbFeasibleSet_iff_dual_nonempty`, `hqpb_strong_duality_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08517

open Set Matrix
open scoped Matrix Pointwise

/-! ### Bilateral Homogeneous Quadratic Programming `(HQPB)` and Strong Duality -/

section HQPB

/-- Primal feasible set `{x | m₁ ≤ x ⬝ᵥ A₁ *ᵥ x ≤ M₁ ∧ m₂ ≤ x ⬝ᵥ A₂ *ᵥ x ≤ M₂}` of the
homogeneous quadratic program `(HQPB)` with two bilateral quadratic constraints. -/
@[nolint defsWithUnderscore]
def hqpbFeasibleSet {n : Type*} [Fintype n] (A₁ A₂ : Matrix n n ℝ) (m₁ M₁ m₂ M₂ : ℝ) :
    Set (n → ℝ) :=
  {x : n → ℝ | m₁ ≤ x ⬝ᵥ A₁ *ᵥ x ∧ x ⬝ᵥ A₁ *ᵥ x ≤ M₁ ∧
    m₂ ≤ x ⬝ᵥ A₂ *ᵥ x ∧ x ⬝ᵥ A₂ *ᵥ x ≤ M₂}

lemma hqpbFeasibleSet_def {n : Type*} [Fintype n] (A₁ A₂ : Matrix n n ℝ) (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂ =
      {x : n → ℝ | m₁ ≤ x ⬝ᵥ A₁ *ᵥ x ∧ x ⬝ᵥ A₁ *ᵥ x ≤ M₁ ∧
        m₂ ≤ x ⬝ᵥ A₂ *ᵥ x ∧ x ⬝ᵥ A₂ *ᵥ x ≤ M₂} := by rfl

@[grind =]
lemma mem_hqpbFeasibleSet_iff {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℝ}
    {m₁ M₁ m₂ M₂ : ℝ} {x : n → ℝ} :
    x ∈ hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂ ↔
      m₁ ≤ x ⬝ᵥ A₁ *ᵥ x ∧ x ⬝ᵥ A₁ *ᵥ x ≤ M₁ ∧ m₂ ≤ x ⬝ᵥ A₂ *ᵥ x ∧ x ⬝ᵥ A₂ *ᵥ x ≤ M₂ := Iff.rfl

/-- Semidefinite dual feasible set of `(HQPB)`, consisting of nonnegative multiplier tuples
`p = (λ₁, μ₁, λ₂, μ₂)` such that `A₀ + (μ₁ - λ₁) • A₁ + (μ₂ - λ₂) • A₂` is positive
semidefinite. -/
@[nolint defsWithUnderscore]
def hqpbDualFeasibleSet {n : Type*} (A₀ A₁ A₂ : Matrix n n ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
    (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂).PosSemidef}

lemma hqpbDualFeasibleSet_def {n : Type*} (A₀ A₁ A₂ : Matrix n n ℝ) :
    hqpbDualFeasibleSet A₀ A₁ A₂ =
      {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
        (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂).PosSemidef} := by rfl

@[grind =]
lemma mem_hqpbDualFeasibleSet_iff {n : Type*} {A₀ A₁ A₂ : Matrix n n ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ hqpbDualFeasibleSet A₀ A₁ A₂ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
        (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂).PosSemidef := Iff.rfl

/-- Dual objective `λ₁ * m₁ - μ₁ * M₁ + λ₂ * m₂ - μ₂ * M₂` of `(HQPB)`. -/
@[nolint defsWithUnderscore]
def hqpbDualObj (m₁ M₁ m₂ M₂ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  p.1 * m₁ - p.2.1 * M₁ + p.2.2.1 * m₂ - p.2.2.2 * M₂

lemma hqpbDualObj_def (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbDualObj m₁ M₁ m₂ M₂ =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 * m₁ - p.2.1 * M₁ + p.2.2.1 * m₂ - p.2.2.2 * M₂ := by rfl

@[simp, grind =]
lemma hqpbDualObj_apply (m₁ M₁ m₂ M₂ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    hqpbDualObj m₁ M₁ m₂ M₂ p = p.1 * m₁ - p.2.1 * M₁ + p.2.2.1 * m₂ - p.2.2.2 * M₂ := by rfl

/-- Extended-real primal optimal value of `(HQPB)`. -/
@[nolint defsWithUnderscore]
noncomputable def hqpbPrimalVal {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) : EReal :=
  sInf ((fun x : n → ℝ ↦ ((x ⬝ᵥ A₀ *ᵥ x : ℝ) : EReal)) '' hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂)

lemma hqpbPrimalVal_def {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbPrimalVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ =
      sInf ((fun x : n → ℝ ↦ ((x ⬝ᵥ A₀ *ᵥ x : ℝ) : EReal)) ''
        hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂) := by rfl

/-- Extended-real semidefinite dual optimal value of `(HQPB)`. -/
@[nolint defsWithUnderscore]
noncomputable def hqpbDualVal {n : Type*} (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) : EReal :=
  sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ ((hqpbDualObj m₁ M₁ m₂ M₂ p : ℝ) : EReal)) ''
    hqpbDualFeasibleSet A₀ A₁ A₂)

lemma hqpbDualVal_def {n : Type*} (A₀ A₁ A₂ : Matrix n n ℝ) (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbDualVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ =
      sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦ ((hqpbDualObj m₁ M₁ m₂ M₂ p : ℝ) : EReal)) ''
        hqpbDualFeasibleSet A₀ A₁ A₂) := by rfl

/-- Standard Lagrangian function of `(HQPB)` associated with multiplier tuple
`p = (λ₁, μ₁, λ₂, μ₂)`. -/
@[nolint defsWithUnderscore]
def hqpbLagrangian {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ) (m₁ M₁ m₂ M₂ : ℝ)
    (x : n → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x ⬝ᵥ A₀ *ᵥ x + p.1 * (m₁ - x ⬝ᵥ A₁ *ᵥ x) + p.2.1 * (x ⬝ᵥ A₁ *ᵥ x - M₁) +
    p.2.2.1 * (m₂ - x ⬝ᵥ A₂ *ᵥ x) + p.2.2.2 * (x ⬝ᵥ A₂ *ᵥ x - M₂)

lemma hqpbLagrangian_def {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ = fun x p ↦
      x ⬝ᵥ A₀ *ᵥ x + p.1 * (m₁ - x ⬝ᵥ A₁ *ᵥ x) + p.2.1 * (x ⬝ᵥ A₁ *ᵥ x - M₁) +
        p.2.2.1 * (m₂ - x ⬝ᵥ A₂ *ᵥ x) + p.2.2.2 * (x ⬝ᵥ A₂ *ᵥ x - M₂) := by rfl

@[simp, grind =]
lemma hqpbLagrangian_apply {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) (x : n → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p =
      x ⬝ᵥ A₀ *ᵥ x + p.1 * (m₁ - x ⬝ᵥ A₁ *ᵥ x) + p.2.1 * (x ⬝ᵥ A₁ *ᵥ x - M₁) +
        p.2.2.1 * (m₂ - x ⬝ᵥ A₂ *ᵥ x) + p.2.2.2 * (x ⬝ᵥ A₂ *ᵥ x - M₂) := by rfl

/-- Extended-real standard Lagrangian dual value `sup_{p ≥ 0} inf_x L(x, p)` of `(HQPB)`. -/
@[nolint defsWithUnderscore]
noncomputable def hqpbLagrangeDualVal {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) : EReal :=
  sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦
    sInf (Set.range fun x : n → ℝ ↦ ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal))) ''
    {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2})

lemma hqpbLagrangeDualVal_def {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbLagrangeDualVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ =
      sSup ((fun p : ℝ × ℝ × ℝ × ℝ ↦
        sInf (Set.range fun x : n → ℝ ↦
          ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal))) ''
        {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2}) := by rfl

private lemma hqpbLagrangian_eq_quad_add_dualObj {n : Type*} [Fintype n]
    (A₀ A₁ A₂ : Matrix n n ℝ) (m₁ M₁ m₂ M₂ : ℝ) (x : n → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p =
      x ⬝ᵥ (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂) *ᵥ x +
        hqpbDualObj m₁ M₁ m₂ M₂ p := by
  simp only [hqpbLagrangian_apply, hqpbDualObj_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private lemma ereal_eq_bot_of_forall_coe_le {z : EReal} (h : ∀ r : ℝ, z ≤ (r : EReal)) :
    z = ⊥ := by
  induction z using EReal.rec with
  | bot => rfl
  | top =>
    have h0 := h 0
    simp at h0
  | coe a =>
    have ha := EReal.coe_le_coe_iff.mp (h (a - 1))
    linarith

/-- Equivalence between the standard Lagrangian dual value and the semidefinite dual value of
`(HQPB)` for any symmetric matrices `A₀, A₁, A₂`. -/
theorem hqpbLagrangeDualVal_eq_hqpbDualVal {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbLagrangeDualVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ = hqpbDualVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ := by
  classical
  rw [hqpbLagrangeDualVal_def, hqpbDualVal_def]
  have hinner : ∀ p : ℝ × ℝ × ℝ × ℝ,
      sInf (Set.range fun x : n → ℝ ↦ ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal)) =
        if (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂).PosSemidef then
          ((hqpbDualObj m₁ M₁ m₂ M₂ p : ℝ) : EReal)
        else ⊥ := fun p ↦ by
    let M : Matrix n n ℝ := A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂
    have hM_symm : M.IsSymm :=
      (hA₀.add (hA₁.smul (p.2.1 - p.1))).add (hA₂.smul (p.2.2.2 - p.2.2.1))
    split_ifs with hPSD
    · refine le_antisymm ?_ ?_
      · refine sInf_le ⟨0, ?_⟩
        change ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ 0 p : ℝ) : EReal) = _
        rw [hqpbLagrangian_eq_quad_add_dualObj]
        simp
      · refine le_sInf ?_
        rintro _ ⟨x, rfl⟩
        change ((hqpbDualObj m₁ M₁ m₂ M₂ p : ℝ) : EReal) ≤
          ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal)
        rw [hqpbLagrangian_eq_quad_add_dualObj, EReal.coe_le_coe_iff]
        have hnn : 0 ≤ x ⬝ᵥ M *ᵥ x := by
          simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg x
        linarith
    · refine ereal_eq_bot_of_forall_coe_le fun r ↦ ?_
      have hnot : ¬ ∀ x : n → ℝ, 0 ≤ star x ⬝ᵥ M *ᵥ x := fun hall ↦
        hPSD (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, hall⟩)
      push Not at hnot
      obtain ⟨x₀, hx₀⟩ := hnot
      rw [star_trivial] at hx₀
      let d : ℝ := hqpbDualObj m₁ M₁ m₂ M₂ p - r + 1
      let R : ℝ := Real.sqrt (max d 0 / (-(x₀ ⬝ᵥ M *ᵥ x₀)))
      have hdiv_nn : 0 ≤ max d 0 / (-(x₀ ⬝ᵥ M *ᵥ x₀)) :=
        div_nonneg (le_max_right _ _) (by linarith)
      have hR_sq : R * R = max d 0 / (-(x₀ ⬝ᵥ M *ᵥ x₀)) := Real.mul_self_sqrt hdiv_nn
      have hmem : ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ (R • x₀) p : ℝ) : EReal) ∈
          Set.range fun x : n → ℝ ↦ ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal) :=
        ⟨R • x₀, rfl⟩
      refine (sInf_le hmem).trans ?_
      rw [hqpbLagrangian_eq_quad_add_dualObj, EReal.coe_le_coe_iff]
      change (R • x₀) ⬝ᵥ M *ᵥ (R • x₀) + hqpbDualObj m₁ M₁ m₂ M₂ p ≤ r
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hprod : R * (R * (x₀ ⬝ᵥ M *ᵥ x₀)) = -max d 0 := by
        rw [← mul_assoc, hR_sq]; field_simp [hx₀.ne]
      have hd_le : hqpbDualObj m₁ M₁ m₂ M₂ p - r + 1 ≤ max d 0 := le_max_left _ _
      linarith
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨p, ⟨hp1, hp2, hp3, hp4⟩, rfl⟩
    change sInf (Set.range fun x : n → ℝ ↦
      ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal)) ≤ _
    rw [hinner p]
    split_ifs with hPSD
    · exact le_sSup ⟨p, ⟨hp1, hp2, hp3, hp4, hPSD⟩, rfl⟩
    · exact bot_le
  · rintro _ ⟨p, ⟨hp1, hp2, hp3, hp4, hPSD⟩, rfl⟩
    have heq : sInf (Set.range fun x : n → ℝ ↦
        ((hqpbLagrangian A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p : ℝ) : EReal)) =
        ((hqpbDualObj m₁ M₁ m₂ M₂ p : ℝ) : EReal) := by
      rw [hinner p]; simp [hPSD]
    change ((hqpbDualObj m₁ M₁ m₂ M₂ p : ℝ) : EReal) ≤ _
    rw [← heq]
    exact le_sSup ⟨p, ⟨hp1, hp2, hp3, hp4⟩, rfl⟩

/-- Pointwise weak duality for `(HQPB)`: for any primal feasible `x` and dual feasible `p`,
`hqpbDualObj m₁ M₁ m₂ M₂ p ≤ x ⬝ᵥ A₀ *ᵥ x`. -/
theorem hqpbDualObj_le_of_mem {n : Type*} [Fintype n] {A₀ A₁ A₂ : Matrix n n ℝ}
    {m₁ M₁ m₂ M₂ : ℝ} {x : n → ℝ} (hx : x ∈ hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ hqpbDualFeasibleSet A₀ A₁ A₂) :
    hqpbDualObj m₁ M₁ m₂ M₂ p ≤ x ⬝ᵥ A₀ *ᵥ x := by
  obtain ⟨hxm₁, hxM₁, hxm₂, hxM₂⟩ := hx
  obtain ⟨hp1, hp2, hp3, hp4, hPSD⟩ := hp
  have hnn : 0 ≤ x ⬝ᵥ (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂) *ᵥ x := by
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg x
  have hl := hqpbLagrangian_eq_quad_add_dualObj A₀ A₁ A₂ m₁ M₁ m₂ M₂ x p
  have h1 : p.1 * (m₁ - x ⬝ᵥ A₁ *ᵥ x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp1 (by linarith)
  have h2 : p.2.1 * (x ⬝ᵥ A₁ *ᵥ x - M₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp2 (by linarith)
  have h3 : p.2.2.1 * (m₂ - x ⬝ᵥ A₂ *ᵥ x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp3 (by linarith)
  have h4 : p.2.2.2 * (x ⬝ᵥ A₂ *ᵥ x - M₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp4 (by linarith)
  rw [hqpbLagrangian_apply] at hl
  linarith

/-- Unconditional `EReal` weak duality for `(HQPB)`: `hqpbDualVal ≤ hqpbPrimalVal`. -/
theorem hqpbDualVal_le_hqpbPrimalVal {n : Type*} [Fintype n] (A₀ A₁ A₂ : Matrix n n ℝ)
    (m₁ M₁ m₂ M₂ : ℝ) :
    hqpbDualVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ ≤ hqpbPrimalVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ := by
  rw [hqpbDualVal_def, hqpbPrimalVal_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hqpbDualObj_le_of_mem hx hp)

/-- Under the two-branch Slater condition of `(HQPB)` (including the `m₂ = M₂` equality case),
the primal feasible set `hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂` is nonempty. -/
theorem hqpbFeasibleSet_nonempty {n : Type*} [Fintype n] {A₁ A₂ : Matrix n n ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) {m₁ M₁ m₂ M₂ : ℝ} (hm₂ : m₂ ≤ M₂)
    (hSlater : if m₂ < M₂ then
        ∃ xTilde : n → ℝ,
          m₁ < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < M₁ ∧
          m₂ < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < M₂
      else
        ∃ xBar xBar' : n → ℝ,
          m₁ < xBar ⬝ᵥ A₁ *ᵥ xBar ∧ xBar ⬝ᵥ A₁ *ᵥ xBar < M₁ ∧
            xBar ⬝ᵥ A₂ *ᵥ xBar < m₂ ∧
          m₁ < xBar' ⬝ᵥ A₁ *ᵥ xBar' ∧ xBar' ⬝ᵥ A₁ *ᵥ xBar' < M₁ ∧
            m₂ < xBar' ⬝ᵥ A₂ *ᵥ xBar') :
    (hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂).Nonempty := by
  by_cases hlt : m₂ < M₂
  · simp only [hlt, ↓reduceIte] at hSlater
    obtain ⟨xTilde, h1, h2, h3, h4⟩ := hSlater
    exact ⟨xTilde, h1.le, h2.le, h3.le, h4.le⟩
  · simp only [hlt, ↓reduceIte] at hSlater
    have hm₂_eq : m₂ = M₂ := le_antisymm hm₂ (not_lt.mp hlt)
    obtain ⟨xBar, xBar', h1, h2, h3, h4, h5, h6⟩ := hSlater
    let u₂ : ℝ := xBar ⬝ᵥ A₂ *ᵥ xBar
    let v₂ : ℝ := xBar' ⬝ᵥ A₂ *ᵥ xBar'
    have huv : 0 < v₂ - u₂ := by dsimp [u₂, v₂]; linarith
    let θ : ℝ := (m₂ - u₂) / (v₂ - u₂)
    have hθ_pos : 0 < θ := div_pos (by dsimp [u₂]; linarith) huv
    have h1θ_pos : 0 < 1 - θ := by
      have : 1 - θ = (v₂ - m₂) / (v₂ - u₂) := by dsimp [θ]; field_simp [huv.ne']; ring
      rw [this]; exact div_pos (by dsimp [v₂]; linarith) huv
    obtain ⟨x₀, hx₀⟩ := Matrix.convex_image_quadFormPair hA₁ hA₂
      ⟨xBar, rfl⟩ ⟨xBar', rfl⟩ h1θ_pos.le hθ_pos.le (by ring)
    have hx₀_1 : x₀ ⬝ᵥ A₁ *ᵥ x₀ = (1 - θ) * (xBar ⬝ᵥ A₁ *ᵥ xBar) +
        θ * (xBar' ⬝ᵥ A₁ *ᵥ xBar') := congrArg Prod.fst hx₀
    have hx₀_2 : x₀ ⬝ᵥ A₂ *ᵥ x₀ = m₂ := by
      have hsnd : x₀ ⬝ᵥ A₂ *ᵥ x₀ = (1 - θ) * u₂ + θ * v₂ := congrArg Prod.snd hx₀
      rw [hsnd]; dsimp [θ]; field_simp [huv.ne']; ring
    refine ⟨x₀, ?_, ?_, hx₀_2.symm.le, ?_⟩
    · rw [hx₀_1]; nlinarith
    · rw [hx₀_1]; nlinarith
    · rw [hx₀_2, hm₂_eq]

private lemma neg_generated_of_generated {n : Type*} {G₁ G₂ G₃ M : Matrix n n ℝ}
    (hM : ∃ r : Fin 3 → ℝ, M = r 0 • G₁ + r 1 • G₂ + r 2 • G₃) :
    ∃ r : Fin 3 → ℝ, -M = r 0 • G₁ + r 1 • G₂ + r 2 • G₃ := by
  obtain ⟨r, rfl⟩ := hM
  refine ⟨fun k ↦ -(r k), ?_⟩
  simp only [neg_smul]
  abel

private lemma pos_neg_part_bilateral_le {a b m M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hmM : m < M) :
    max (b - a) 0 - max (a - b) 0 = b - a ∧
      a * m - b * M ≤ max (a - b) 0 * m - max (b - a) 0 * M := by
  rcases le_total a b with hab | hba
  · have h1 : max (b - a) 0 = b - a := max_eq_left (sub_nonneg.mpr hab)
    have h2 : max (a - b) 0 = 0 := max_eq_right (sub_nonpos.mpr hab)
    rw [h1, h2]
    refine ⟨by ring, ?_⟩
    have hprod : 0 ≤ a * (M - m) := mul_nonneg ha (sub_pos.mpr hmM).le
    linarith
  · have h1 : max (b - a) 0 = 0 := max_eq_right (sub_nonpos.mpr hba)
    have h2 : max (a - b) 0 = a - b := max_eq_left (sub_nonneg.mpr hba)
    rw [h1, h2]
    refine ⟨by ring, ?_⟩
    have hprod : 0 ≤ b * (M - m) := mul_nonneg hb (sub_pos.mpr hmM).le
    linarith

private lemma exists_mem_hqpbDualFeasibleSet_of_forall_le {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hGen : (∃ s₀ s₁ s₂ : ℝ, (s₀ • A₀ + s₁ • A₁ + s₂ • A₂).PosDef) ∨
      Module.finrank ℝ (Submodule.span ℝ {A₀, A₁, A₂}) < 3)
    {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : m₁ < M₁) (hm₂ : m₂ ≤ M₂)
    (hSlater : if m₂ < M₂ then
        ∃ xTilde : n → ℝ,
          m₁ < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < M₁ ∧
          m₂ < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < M₂
      else
        ∃ xBar xBar' : n → ℝ,
          m₁ < xBar ⬝ᵥ A₁ *ᵥ xBar ∧ xBar ⬝ᵥ A₁ *ᵥ xBar < M₁ ∧
            xBar ⬝ᵥ A₂ *ᵥ xBar < m₂ ∧
          m₁ < xBar' ⬝ᵥ A₁ *ᵥ xBar' ∧ xBar' ⬝ᵥ A₁ *ᵥ xBar' < M₁ ∧
            m₂ < xBar' ⬝ᵥ A₂ *ᵥ xBar')
    {γ : ℝ} (hγ : ∀ x ∈ hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂, γ ≤ x ⬝ᵥ A₀ *ᵥ x) :
    ∃ p ∈ hqpbDualFeasibleSet A₀ A₁ A₂, γ ≤ hqpbDualObj m₁ M₁ m₂ M₂ p := by
  obtain ⟨G₁, G₂, G₃, hG₁, hG₂, hG₃, hPD, hr₀, hr₁, hr₂⟩ :=
    exists_posDef_triple_generators_of_hqpb hA₀ hA₁ hA₂ hGen
  obtain ⟨rn₁, hrn₁⟩ := neg_generated_of_generated hr₁
  obtain ⟨rn₂, hrn₂⟩ := neg_generated_of_generated hr₂
  obtain ⟨r₁, hr₁⟩ := hr₁
  obtain ⟨r₂, hr₂⟩ := hr₂
  by_cases hlt : m₂ < M₂
  · simp only [hlt, ↓reduceIte] at hSlater
    obtain ⟨xTilde, ht1, ht2, ht3, ht4⟩ := hSlater
    let B : Fin 4 → Matrix n n ℝ := ![-A₁, A₁, -A₂, A₂]
    let β : Fin 4 → ℝ := ![-m₁, M₁, -m₂, M₂]
    have hB_gen : ∃ r : Fin 4 → Fin 3 → ℝ, ∀ i,
        B i = r i 0 • G₁ + r i 1 • G₂ + r i 2 • G₃ :=
      ⟨![rn₁, r₁, rn₂, r₂], fun i ↦ by fin_cases i <;> assumption⟩
    have hSlater₄ : ∃ xBar : n → ℝ, ∀ i : Fin 4, xBar ⬝ᵥ B i *ᵥ xBar < β i := by
      refine ⟨xTilde, fun i ↦ ?_⟩
      fin_cases i
      · change xTilde ⬝ᵥ (-A₁) *ᵥ xTilde < -m₁
        rw [Matrix.neg_mulVec, dotProduct_neg]; linarith
      · exact ht2
      · change xTilde ⬝ᵥ (-A₂) *ᵥ xTilde < -m₂
        rw [Matrix.neg_mulVec, dotProduct_neg]; linarith
      · exact ht4
    have himp : ∀ x : n → ℝ, (∀ i : Fin 4, x ⬝ᵥ B i *ᵥ x ≤ β i) → γ ≤ x ⬝ᵥ A₀ *ᵥ x := by
      intro x hx
      refine hγ x ⟨?_, hx 1, ?_, hx 3⟩
      · have h0 := hx 0; change x ⬝ᵥ (-A₁) *ᵥ x ≤ -m₁ at h0
        rw [Matrix.neg_mulVec, dotProduct_neg] at h0; linarith
      · have h2 := hx 2; change x ⬝ᵥ (-A₂) *ᵥ x ≤ -m₂ at h2
        rw [Matrix.neg_mulVec, dotProduct_neg] at h2; linarith
    obtain ⟨t, ht, hPSD, hβ⟩ :=
      (sLemma_further_extended_iff hn hG₁ hG₂ hG₃ hPD hr₀ hB_gen hSlater₄).mp himp
    obtain ⟨hdiff₁, hle₁⟩ := pos_neg_part_bilateral_le (ht 0) (ht 1) hm₁
    refine ⟨(max (t 0 - t 1) 0, max (t 1 - t 0) 0, t 2, t 3),
      ⟨le_max_right _ _, le_max_right _ _, ht 2, ht 3, ?_⟩, ?_⟩
    · dsimp only
      rw [hdiff₁]
      have hmat : A₀ + ∑ i : Fin 4, t i • B i =
          A₀ + (t 1 - t 0) • A₁ + (t 3 - t 2) • A₂ := by
        rw [Fin.sum_univ_four]
        dsimp [B]
        simp only [smul_neg, sub_smul]
        abel
      rwa [← hmat]
    · rw [Fin.sum_univ_four] at hβ
      dsimp [β, hqpbDualObj] at hβ ⊢
      linarith
  · simp only [hlt, ↓reduceIte] at hSlater
    have hm₂_eq : m₂ = M₂ := le_antisymm hm₂ (not_lt.mp hlt)
    obtain ⟨xBar, xBar', h1, h2, h3, h4, h5, h6⟩ := hSlater
    let B : Fin 3 → Matrix n n ℝ := ![A₂, -A₁, A₁]
    let β : Fin 3 → ℝ := ![m₂, -m₁, M₁]
    have hB_gen : ∃ r : Fin 3 → Fin 3 → ℝ, ∀ i,
        B i = r i 0 • G₁ + r i 1 • G₂ + r i 2 • G₃ :=
      ⟨![r₂, rn₁, r₁], fun i ↦ by fin_cases i <;> assumption⟩
    have hSl₁ : ∃ z : n → ℝ, ∀ i : Fin 3, z ⬝ᵥ B i *ᵥ z < β i := by
      refine ⟨xBar, fun i ↦ ?_⟩
      fin_cases i
      · exact h3
      · change xBar ⬝ᵥ (-A₁) *ᵥ xBar < -m₁
        rw [Matrix.neg_mulVec, dotProduct_neg]; linarith
      · exact h2
    have hSl₂ : ∃ z' : n → ℝ, β 0 < z' ⬝ᵥ B 0 *ᵥ z' ∧
        ∀ i : Fin 2, z' ⬝ᵥ B i.succ *ᵥ z' < β i.succ := by
      refine ⟨xBar', h6, fun i ↦ ?_⟩
      fin_cases i
      · change xBar' ⬝ᵥ (-A₁) *ᵥ xBar' < -m₁
        rw [Matrix.neg_mulVec, dotProduct_neg]; linarith
      · exact h5
    have himp : ∀ x : n → ℝ, x ⬝ᵥ B 0 *ᵥ x = β 0 →
        (∀ i : Fin 2, x ⬝ᵥ B i.succ *ᵥ x ≤ β i.succ) → γ ≤ x ⬝ᵥ A₀ *ᵥ x := by
      intro x hx0 hxs
      refine hγ x ⟨?_, hxs 1, ?_, ?_⟩
      · have h0 := hxs 0; change x ⬝ᵥ (-A₁) *ᵥ x ≤ -m₁ at h0
        rw [Matrix.neg_mulVec, dotProduct_neg] at h0; linarith
      · dsimp [B, β] at hx0; linarith
      · dsimp [B, β] at hx0; linarith
    obtain ⟨t, ht, hPSD, hβ⟩ := (sLemma_further_extended_eq_iff (k := 2)
      hn hG₁ hG₂ hG₃ hPD hr₀ hB_gen hSl₁ hSl₂).mp himp
    obtain ⟨hdiff₁, hle₁⟩ := pos_neg_part_bilateral_le (ht 0) (ht 1) hm₁
    have hdiff₁' : max (t 2 - t 1) 0 - max (t 1 - t 2) 0 = t 2 - t 1 := hdiff₁
    have hle₁' : t 1 * m₁ - t 2 * M₁ ≤ max (t 1 - t 2) 0 * m₁ - max (t 2 - t 1) 0 * M₁ := hle₁
    let lam₂ : ℝ := max (-t 0) 0
    let mu₂ : ℝ := max (t 0) 0
    have hdiff₂ : mu₂ - lam₂ = t 0 := by
      dsimp [lam₂, mu₂]
      rcases le_total 0 (t 0) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    refine ⟨(max (t 1 - t 2) 0, max (t 2 - t 1) 0, lam₂, mu₂),
      ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_⟩, ?_⟩
    · dsimp only
      rw [hdiff₁', hdiff₂]
      have hmat : A₀ + ∑ i : Fin 3, t i • B i =
          A₀ + (t 2 - t 1) • A₁ + t 0 • A₂ := by
        rw [Fin.sum_univ_three]
        dsimp [B]
        simp only [smul_neg, sub_smul]
        abel
      rwa [← hmat]
    · rw [Fin.sum_univ_three] at hβ
      dsimp [β] at hβ
      rw [hqpbDualObj_apply, ← hm₂_eq]
      have hmul : lam₂ * m₂ - mu₂ * m₂ = -(t 0 * m₂) := by
        calc lam₂ * m₂ - mu₂ * m₂ = -(mu₂ - lam₂) * m₂ := by ring
          _ = -(t 0 * m₂) := by rw [hdiff₂]; ring
      dsimp only
      linarith

/-- **Unconditional `EReal` Strong Duality for `(HQPB)`**: in dimension `3 ≤ Fintype.card n`,
for symmetric matrices `A₀, A₁, A₂` that either admit a positive definite linear combination or
span a subspace of dimension `< 3`, with `m₁ < M₁`, `m₂ ≤ M₂`, and the two-branch Slater
condition, the primal and dual optimal values of `(HQPB)` coincide in `EReal` (including when
both equal `⊥`). -/
theorem hqpbPrimalVal_eq_hqpbDualVal {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hGen : (∃ s₀ s₁ s₂ : ℝ, (s₀ • A₀ + s₁ • A₁ + s₂ • A₂).PosDef) ∨
      Module.finrank ℝ (Submodule.span ℝ {A₀, A₁, A₂}) < 3)
    {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : m₁ < M₁) (hm₂ : m₂ ≤ M₂)
    (hSlater : if m₂ < M₂ then
        ∃ xTilde : n → ℝ,
          m₁ < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < M₁ ∧
          m₂ < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < M₂
      else
        ∃ xBar xBar' : n → ℝ,
          m₁ < xBar ⬝ᵥ A₁ *ᵥ xBar ∧ xBar ⬝ᵥ A₁ *ᵥ xBar < M₁ ∧
            xBar ⬝ᵥ A₂ *ᵥ xBar < m₂ ∧
          m₁ < xBar' ⬝ᵥ A₁ *ᵥ xBar' ∧ xBar' ⬝ᵥ A₁ *ᵥ xBar' < M₁ ∧
            m₂ < xBar' ⬝ᵥ A₂ *ᵥ xBar') :
    hqpbPrimalVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ = hqpbDualVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ := by
  refine le_antisymm ?_ (hqpbDualVal_le_hqpbPrimalVal A₀ A₁ A₂ m₁ M₁ m₂ M₂)
  obtain ⟨x₀, hx₀⟩ := hqpbFeasibleSet_nonempty hA₁ hA₂ hm₂ hSlater
  have hlt_top : hqpbPrimalVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ < ⊤ := by
    refine lt_of_le_of_lt (sInf_le ⟨x₀, hx₀, rfl⟩) ?_
    exact EReal.coe_lt_top _
  generalize hp_eq : hqpbPrimalVal A₀ A₁ A₂ m₁ M₁ m₂ M₂ = v at hlt_top ⊢
  induction v using EReal.rec with
  | bot => exact bot_le
  | top => exact False.elim ((lt_irrefl ⊤) hlt_top)
  | coe γ =>
    have hγ : ∀ x ∈ hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂, γ ≤ x ⬝ᵥ A₀ *ᵥ x := fun x hx ↦ by
      have hle : (γ : EReal) ≤ ((x ⬝ᵥ A₀ *ᵥ x : ℝ) : EReal) := by
        rw [← hp_eq]; exact sInf_le ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    obtain ⟨p, hp, hgp⟩ := exists_mem_hqpbDualFeasibleSet_of_forall_le
      hn hA₀ hA₁ hA₂ hGen hm₁ hm₂ hSlater hγ
    exact (EReal.coe_le_coe_iff.mpr hgp).trans (le_sSup ⟨p, hp, rfl⟩)

/-- **Boundedness-below characterization for `(HQPB)`**: under the `(HQPB)` assumptions, the
primal objective is bounded below on `hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂` if and only if the
semidefinite dual feasible set `hqpbDualFeasibleSet A₀ A₁ A₂` is nonempty. -/
theorem bddBelow_hqpbFeasibleSet_iff_dual_nonempty {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hGen : (∃ s₀ s₁ s₂ : ℝ, (s₀ • A₀ + s₁ • A₁ + s₂ • A₂).PosDef) ∨
      Module.finrank ℝ (Submodule.span ℝ {A₀, A₁, A₂}) < 3)
    {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : m₁ < M₁) (hm₂ : m₂ ≤ M₂)
    (hSlater : if m₂ < M₂ then
        ∃ xTilde : n → ℝ,
          m₁ < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < M₁ ∧
          m₂ < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < M₂
      else
        ∃ xBar xBar' : n → ℝ,
          m₁ < xBar ⬝ᵥ A₁ *ᵥ xBar ∧ xBar ⬝ᵥ A₁ *ᵥ xBar < M₁ ∧
            xBar ⬝ᵥ A₂ *ᵥ xBar < m₂ ∧
          m₁ < xBar' ⬝ᵥ A₁ *ᵥ xBar' ∧ xBar' ⬝ᵥ A₁ *ᵥ xBar' < M₁ ∧
            m₂ < xBar' ⬝ᵥ A₂ *ᵥ xBar') :
    BddBelow ((fun x : n → ℝ ↦ x ⬝ᵥ A₀ *ᵥ x) '' hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂) ↔
      (hqpbDualFeasibleSet A₀ A₁ A₂).Nonempty := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨hqpbDualObj m₁ M₁ m₂ M₂ p, ?_⟩⟩
  · obtain ⟨p, hp, -⟩ := exists_mem_hqpbDualFeasibleSet_of_forall_le
      hn hA₀ hA₁ hA₂ hGen hm₁ hm₂ hSlater (fun x hx ↦ hγ ⟨x, hx, rfl⟩)
    exact ⟨p, hp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hqpbDualObj_le_of_mem hx hp

/-- **Sharp `ℝ`-Valued Strong Duality for `(HQPB)`**: under the `(HQPB)` assumptions, whenever the
primal objective image is bounded below (equivalently, the dual feasible set is nonempty), the
primal objective image is nonempty and bounded below, the dual objective image is nonempty and
bounded above, and `sInf (primal image) = sSup (dual image)` in `ℝ`. -/
theorem hqpb_strong_duality_real {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hGen : (∃ s₀ s₁ s₂ : ℝ, (s₀ • A₀ + s₁ • A₁ + s₂ • A₂).PosDef) ∨
      Module.finrank ℝ (Submodule.span ℝ {A₀, A₁, A₂}) < 3)
    {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : m₁ < M₁) (hm₂ : m₂ ≤ M₂)
    (hSlater : if m₂ < M₂ then
        ∃ xTilde : n → ℝ,
          m₁ < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < M₁ ∧
          m₂ < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < M₂
      else
        ∃ xBar xBar' : n → ℝ,
          m₁ < xBar ⬝ᵥ A₁ *ᵥ xBar ∧ xBar ⬝ᵥ A₁ *ᵥ xBar < M₁ ∧
            xBar ⬝ᵥ A₂ *ᵥ xBar < m₂ ∧
          m₁ < xBar' ⬝ᵥ A₁ *ᵥ xBar' ∧ xBar' ⬝ᵥ A₁ *ᵥ xBar' < M₁ ∧
            m₂ < xBar' ⬝ᵥ A₂ *ᵥ xBar')
    (hBdd : BddBelow ((fun x : n → ℝ ↦ x ⬝ᵥ A₀ *ᵥ x) '' hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂)) :
    ((fun x : n → ℝ ↦ x ⬝ᵥ A₀ *ᵥ x) '' hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂).Nonempty ∧
    (hqpbDualObj m₁ M₁ m₂ M₂ '' hqpbDualFeasibleSet A₀ A₁ A₂).Nonempty ∧
    BddAbove (hqpbDualObj m₁ M₁ m₂ M₂ '' hqpbDualFeasibleSet A₀ A₁ A₂) ∧
    sInf ((fun x : n → ℝ ↦ x ⬝ᵥ A₀ *ᵥ x) '' hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂) =
      sSup (hqpbDualObj m₁ M₁ m₂ M₂ '' hqpbDualFeasibleSet A₀ A₁ A₂) := by
  let P := (fun x : n → ℝ ↦ x ⬝ᵥ A₀ *ᵥ x) '' hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂
  let D := hqpbDualObj m₁ M₁ m₂ M₂ '' hqpbDualFeasibleSet A₀ A₁ A₂
  obtain ⟨x₀, hx₀⟩ := hqpbFeasibleSet_nonempty hA₁ hA₂ hm₂ hSlater
  have hP_ne : P.Nonempty := ⟨x₀ ⬝ᵥ A₀ *ᵥ x₀, x₀, hx₀, rfl⟩
  obtain ⟨p₀, hp₀⟩ := (bddBelow_hqpbFeasibleSet_iff_dual_nonempty
    hn hA₀ hA₁ hA₂ hGen hm₁ hm₂ hSlater).mp hBdd
  have hD_ne : D.Nonempty := ⟨hqpbDualObj m₁ M₁ m₂ M₂ p₀, p₀, hp₀, rfl⟩
  have hD_bdd : BddAbove D := ⟨x₀ ⬝ᵥ A₀ *ᵥ x₀, by
    rintro _ ⟨p, hp, rfl⟩; exact hqpbDualObj_le_of_mem hx₀ hp⟩
  refine ⟨hP_ne, hD_ne, hD_bdd, le_antisymm ?_ ?_⟩
  · have hle : ∀ x ∈ hqpbFeasibleSet A₁ A₂ m₁ M₁ m₂ M₂, sInf P ≤ x ⬝ᵥ A₀ *ᵥ x :=
      fun x hx ↦ csInf_le hBdd ⟨x, hx, rfl⟩
    obtain ⟨pStar, hpStar, hge⟩ := exists_mem_hqpbDualFeasibleSet_of_forall_le
      hn hA₀ hA₁ hA₂ hGen hm₁ hm₂ hSlater hle
    exact hge.trans (le_csSup hD_bdd ⟨pStar, hpStar, rfl⟩)
  · refine csSup_le hD_ne ?_
    rintro _ ⟨p, hp, rfl⟩
    refine le_csInf hP_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hqpbDualObj_le_of_mem hx hp

/-- **Unbounded-below `(HQPB)` witness on `Fin 3`**: even when `A₀, A₁, A₂` are symmetric,
`(-1) • A₀ + 1 • A₁ + 1 • A₂ = 1` is positive definite, and strict Slater feasibility holds,
`(HQPB)` can be unbounded below (`hqpbPrimalVal = ⊥ = hqpbDualVal` with empty dual feasible set),
confirming necessity of extended-real `EReal` values or an explicit `BddBelow` guard. -/
theorem exists_hqpb_unbounded_below_fin_three :
    ∃ A₀ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ,
      A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      ((-1 : ℝ) • A₀ + (1 : ℝ) • A₁ + (1 : ℝ) • A₂).PosDef ∧
      (∃ xTilde : Fin 3 → ℝ,
        0 < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < 2 ∧
        0 < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < 2) ∧
      hqpbDualFeasibleSet A₀ A₁ A₂ = ∅ ∧
      hqpbPrimalVal A₀ A₁ A₂ 0 2 0 2 = ⊥ ∧
      hqpbDualVal A₀ A₁ A₂ 0 2 0 2 = ⊥ := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, -1]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 0]
  have hcomb : (-1 : ℝ) • A₀ + (1 : ℝ) • A₁ + (1 : ℝ) • A₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, A₁, A₂]
  have hPD : ((-1 : ℝ) • A₀ + (1 : ℝ) • A₁ + (1 : ℝ) • A₂).PosDef := by
    rw [hcomb]; exact Matrix.PosDef.one
  have hSl : ∃ xTilde : Fin 3 → ℝ,
      0 < xTilde ⬝ᵥ A₁ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₁ *ᵥ xTilde < 2 ∧
      0 < xTilde ⬝ᵥ A₂ *ᵥ xTilde ∧ xTilde ⬝ᵥ A₂ *ᵥ xTilde < 2 :=
    ⟨![1, 1, 0], by simp [A₁, A₂, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]⟩
  have hDualEmpty : hqpbDualFeasibleSet A₀ A₁ A₂ = ∅ := by
    ext p
    simp only [mem_hqpbDualFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, hPSD⟩
    have hnn := hPSD.dotProduct_mulVec_nonneg ![0, 0, 1]
    have heval : star (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
        (A₀ + (p.2.1 - p.1) • A₁ + (p.2.2.2 - p.2.2.1) • A₂) *ᵥ ![0, 0, 1] = -1 := by
      simp [A₀, A₁, A₂, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
        dotProduct, Fin.sum_univ_three]
    linarith
  have hDualBot : hqpbDualVal A₀ A₁ A₂ 0 2 0 2 = ⊥ := by
    rw [hqpbDualVal_def, hDualEmpty, Set.image_empty, sSup_empty]
  have hPrimalEqDual : hqpbPrimalVal A₀ A₁ A₂ 0 2 0 2 = hqpbDualVal A₀ A₁ A₂ 0 2 0 2 :=
    hqpbPrimalVal_eq_hqpbDualVal (by simp) (Matrix.isSymm_diagonal _)
      (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) (Or.inl ⟨-1, 1, 1, hPD⟩)
      (by norm_num) (by norm_num) (by simpa using hSl)
  exact ⟨A₀, A₁, A₂, Matrix.isSymm_diagonal _, Matrix.isSymm_diagonal _,
    Matrix.isSymm_diagonal _, hPD, hSl, hDualEmpty, hPrimalEqDual.trans hDualBot, hDualBot⟩

end HQPB

end Papers.arxiv_2108_08517
