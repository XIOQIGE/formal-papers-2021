module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Guyard, Cédric Herzet, Clément Elvira,
   "Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the
   solution support", arXiv:2110.07281, https://arxiv.org/abs/2110.07281. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07281.SafeScreening
public import Papers.arxiv_2110_07281.WeightedProblem

/-!
# Safe Relaxing for Non-Negative Elastic-Net

This module formalizes the safe relaxing methodology for the non-negative Elastic-Net problem:
safe active (strictly positive) index subsets, equivalence with the partially unconstrained primal
problem where nonnegativity constraints on `J` are dropped, the exact bilevel quadratic
decomposition, the reduced weighted Elastic-Net subproblem, the ideal primal-dual relaxing test,
exact inner-product infimum evaluation on safe spheres, and the safe sphere relaxing rule.

## Main declarations

* `Papers.arxiv_2110_07281.IsSafeRelaxingSet`,
  `Papers.arxiv_2110_07281.IsRelaxedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.isRelaxedPrimalMinimizer_iff_eq_primalMinimizer`: safe positive-index
  sets and partially unconstrained primal equivalence.
* `Papers.arxiv_2110_07281.relaxHessian`, `Papers.arxiv_2110_07281.relaxMat`,
  `Papers.arxiv_2110_07281.relaxVec`, `Papers.arxiv_2110_07281.reducedDict`,
  `Papers.arxiv_2110_07281.reducedLam`, `Papers.arxiv_2110_07281.reducedObs`,
  `Papers.arxiv_2110_07281.reducedMetric`: closed-form relaxing operators and reduced problem
  parameters.
* `Papers.arxiv_2110_07281.blockLift`,
  `Papers.arxiv_2110_07281.primalObj_blockLift_eq`,
  `Papers.arxiv_2110_07281.inner_min_relax`,
  `Papers.arxiv_2110_07281.reduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.relaxReduced_minimizer_eq`: bilevel optimality, reduced weighted
  subproblem equivalence, and exact solution reconstruction.
* `Papers.arxiv_2110_07281.ideal_relaxing_test_iff`,
  `Papers.arxiv_2110_07281.sInf_inner_safeSphere`,
  `Papers.arxiv_2110_07281.sInf_inner_colAtom_safeSphere_unit`,
  `Papers.arxiv_2110_07281.primalMinimizer_pos_of_safeSphere_relaxing`,
  `Papers.arxiv_2110_07281.relaxedSet`,
  `Papers.arxiv_2110_07281.isSafeRelaxingSet_relaxedSet`: ideal relaxing test, safe sphere
  infimum, and safe sphere relaxing rule.

## Source correspondence

Read against `arXiv:2110.07281` (`sections/relaxing.tex`):

* `\label{eq:subset nonzero}`, `\label{eq:relaxed primal full 3a}`:
  `Papers.arxiv_2110_07281.IsSafeRelaxingSet`,
  `Papers.arxiv_2110_07281.IsRelaxedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.isRelaxedPrimalMinimizer_iff_eq_primalMinimizer`.
* `\label{eq:relaxed primal full 3}`,
  `\label{eq:relaxing-relation-data}`:
  `Papers.arxiv_2110_07281.relaxHessian`, `Papers.arxiv_2110_07281.relaxMat`,
  `Papers.arxiv_2110_07281.relaxVec`, `Papers.arxiv_2110_07281.primalObj_blockLift_eq`,
  `Papers.arxiv_2110_07281.inner_min_relax`.
* `\label{eq: relax reduced problem A}`,
  `\label{eq:update Ar}`–`\label{eq:def reducedNormTwo}`:
  `Papers.arxiv_2110_07281.reducedDict`, `Papers.arxiv_2110_07281.reducedLam`,
  `Papers.arxiv_2110_07281.reducedObs`, `Papers.arxiv_2110_07281.reducedMetric`,
  `Papers.arxiv_2110_07281.reduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.relaxReduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_relax_coupling`.
* `\label{eq:ideal-relaxing-test bis}`: `Papers.arxiv_2110_07281.ideal_relaxing_test_iff`.
* `\label{eq:relaxing-test}`: `Papers.arxiv_2110_07281.sInf_inner_safeSphere`,
  `Papers.arxiv_2110_07281.sInf_inner_colAtom_safeSphere_unit`,
  `Papers.arxiv_2110_07281.primalMinimizer_pos_of_safeSphere_relaxing`,
  `Papers.arxiv_2110_07281.relaxedSet`,
  `Papers.arxiv_2110_07281.isSafeRelaxingSet_relaxedSet`.

## Formalization Notes

* `\label{eq:relaxing-relation-data-B}` (`sections/relaxing.tex:54`): the source prints an
  extraneous leading minus sign in `b = -(A_Jᵀ A_J + ε I)⁻¹ (A_Jᵀ y - λ_J)`. Here `relaxVec`
  implements the repaired formula `+(A_Jᵀ A_J + ε I)⁻¹ (A_Jᵀ y - λ_J)`, and a counterexample
  to the signed formula is proved in `Papers.arxiv_2110_07281.Errata`.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2110_07281

/-! ### 1. Safe relaxing subsets and partially unconstrained primal equivalence -/

section RelaxedPrimal

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A subset `J : Finset n` is a safe relaxing set if `0 < x⋆(j)` for all `j ∈ J`. -/
def IsSafeRelaxingSet (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (J : Finset n) : Prop :=
  ∀ j ∈ J, 0 < primalMinimizer A y lam eps j

/-- Definitional equation for `IsSafeRelaxingSet`. -/
theorem isSafeRelaxingSet_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (J : Finset n) :
    IsSafeRelaxingSet A y lam eps J = ∀ j ∈ J, 0 < primalMinimizer A y lam eps j :=
  rfl

@[simp, grind =]
theorem isSafeRelaxingSet_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {J : Finset n} :
    IsSafeRelaxingSet A y lam eps J ↔ ∀ j ∈ J, 0 < primalMinimizer A y lam eps j :=
  Iff.rfl

theorem isSafeRelaxingSet_empty (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    IsSafeRelaxingSet A y lam eps ∅ := by
  simp [isSafeRelaxingSet_iff]

theorem isSafeRelaxingSet_union [DecidableEq n] {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {J₁ J₂ : Finset n}
    (h₁ : IsSafeRelaxingSet A y lam eps J₁) (h₂ : IsSafeRelaxingSet A y lam eps J₂) :
    IsSafeRelaxingSet A y lam eps (J₁ ∪ J₂) := by
  intro j hj
  rcases Finset.mem_union.mp hj with hi₁ | hi₂
  · exact h₁ j hi₁
  · exact h₂ j hi₂

/-- Partially unconstrained minimization predicate where nonnegativity constraints are enforced
only on `Jᶜ` (`x_{Jᶜ} ≥ 0`) while `x_J` ranges freely over `ℝ^{|J|}`. -/
def IsRelaxedPrimalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (J : Finset n) (x : EuclideanSpace ℝ n) : Prop :=
  (∀ i ∉ J, 0 ≤ x i) ∧
    ∀ z : EuclideanSpace ℝ n, (∀ i ∉ J, 0 ≤ z i) →
      primalObj A y lam eps x ≤ primalObj A y lam eps z

/-- Definitional equation for `IsRelaxedPrimalMinimizer`. -/
theorem isRelaxedPrimalMinimizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (J : Finset n) (x : EuclideanSpace ℝ n) :
    IsRelaxedPrimalMinimizer A y lam eps J x =
      ((∀ i ∉ J, 0 ≤ x i) ∧
        ∀ z : EuclideanSpace ℝ n, (∀ i ∉ J, 0 ≤ z i) →
          primalObj A y lam eps x ≤ primalObj A y lam eps z) :=
  rfl

@[simp, grind =]
theorem isRelaxedPrimalMinimizer_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {J : Finset n} {x : EuclideanSpace ℝ n} :
    IsRelaxedPrimalMinimizer A y lam eps J x ↔
      (∀ i ∉ J, 0 ≤ x i) ∧
        ∀ z : EuclideanSpace ℝ n, (∀ i ∉ J, 0 ≤ z i) →
          primalObj A y lam eps x ≤ primalObj A y lam eps z :=
  Iff.rfl

omit [Fintype m] [Fintype n] in
/-- If `0 < x j` for every `j` in a finite set `J`, then for any direction `d` there exists
`t₀ > 0` such that `0 ≤ x j + t * d j` for all `t ∈ (0, t₀]` and all `j ∈ J`. -/
theorem exists_pos_forall_mem_nonneg (J : Finset n) {x : n → ℝ} (hx : ∀ j ∈ J, 0 < x j)
    (d : n → ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioc 0 t₀, ∀ j ∈ J, 0 ≤ x j + t * d j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, fun _ _ _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
  | @insert a s has ih =>
    obtain ⟨t₁, ht₁_pos, ht₁⟩ := ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    have hxa_pos : 0 < x a := hx a (Finset.mem_insert_self a s)
    by_cases hda : 0 ≤ d a
    · refine ⟨t₁, ht₁_pos, fun t ht j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact add_nonneg hxa_pos.le (mul_nonneg ht.1.le hda)
      · exact ht₁ t ht j hjs
    · have hda_neg : d a < 0 := not_le.mp hda
      let t₂ : ℝ := -x a / d a
      have ht₂_pos : 0 < t₂ := div_pos_of_neg_of_neg (neg_lt_zero.mpr hxa_pos) hda_neg
      refine ⟨min t₁ t₂, lt_min ht₁_pos ht₂_pos, fun t ht j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with hj_eq | hjs
      · subst hj_eq
        have hle : t ≤ -x j / d j := ht.2.trans (min_le_right _ _)
        have hmul : (-x j / d j) * d j ≤ t * d j := mul_le_mul_of_nonpos_right hle hda_neg.le
        have hcancel : (-x j / d j) * d j = -x j := div_mul_cancel₀ (-x j) hda_neg.ne
        linarith
      · exact ht₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ j hjs

private lemma primalObj_ray_expansion (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (x d : EuclideanSpace ℝ n) (t : ℝ) :
    primalObj A y lam eps (x + t • d) - primalObj A y lam eps x =
      t * (∑ i, (eps * x i -
        ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) * d i) +
      t ^ 2 * (1 / 2 * ‖WithLp.toLp 2 (A *ᵥ d.ofLp)‖ ^ 2 + eps / 2 * ‖d‖ ^ 2) := by
  have hsub := primalObj_sub_eq A y lam eps x (x + t • d)
  have hdiff : (x + t • d) - x = t • d := add_sub_cancel_left x (t • d)
  rw [hdiff] at hsub
  have hmul : WithLp.toLp 2 (A *ᵥ (t • d).ofLp) = t • WithLp.toLp 2 (A *ᵥ d.ofLp) := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  rw [hmul, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at hsub
  simp only [WithLp.ofLp_add, Pi.add_apply, add_sub_cancel_left] at hsub
  have hlin :
      ∑ i, (eps * x i - ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) *
          (t • d) i =
        t * ∑ i, (eps * x i -
          ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) * d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub, hlin]
  ring

private lemma kkt_grad_dot_nonneg (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {J : Finset n} (hJ : IsSafeRelaxingSet A y lam eps J)
    {z : EuclideanSpace ℝ n} (hz : ∀ i ∉ J, 0 ≤ z i) :
    let xOpt := primalMinimizer A y lam eps
    0 ≤ ∑ i, (eps * xOpt i -
      ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ xOpt.ofLp)).ofLp) i - lam i)) * (z i - xOpt i) := by
  intro xOpt
  let uOpt := dualMaximizer A y lam eps
  have hkkt := primalMinimizer_eq_posPart A y hlam heps
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hkkt_i : xOpt i = 1 / eps * max ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) 0 := by
    simpa [xOpt, uOpt] using congr_fun (congrArg WithLp.ofLp hkkt) i
  by_cases hiJ : i ∈ J
  · have hx_pos : 0 < xOpt i := hJ i hiJ
    have hdiff_pos : 0 < (Aᵀ *ᵥ uOpt.ofLp) i - lam i := by
      by_contra hle
      rw [max_eq_right (not_lt.mp hle), mul_zero] at hkkt_i
      linarith
    have hzero : eps * xOpt i - ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) = 0 := by
      rw [hkkt_i, max_eq_left hdiff_pos.le]
      field_simp [heps.ne']
      ring
    change (eps * xOpt i - ((Aᵀ *ᵥ uOpt.ofLp) i - lam i)) * (z i - xOpt i) ≥ 0
    rw [hzero, zero_mul]
  · by_cases hpos : 0 < (Aᵀ *ᵥ uOpt.ofLp) i - lam i
    · have hzero : eps * xOpt i - ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) = 0 := by
        rw [hkkt_i, max_eq_left hpos.le]
        field_simp [heps.ne']
        ring
      change (eps * xOpt i - ((Aᵀ *ᵥ uOpt.ofLp) i - lam i)) * (z i - xOpt i) ≥ 0
      rw [hzero, zero_mul]
    · have hle : (Aᵀ *ᵥ uOpt.ofLp) i - lam i ≤ 0 := not_lt.mp hpos
      have hx0 : xOpt i = 0 := by rw [hkkt_i, max_eq_right hle, mul_zero]
      have hg : 0 ≤ eps * xOpt i - ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) := by
        rw [hx0, mul_zero]
        linarith
      have hd : 0 ≤ z i - xOpt i := by
        rw [hx0, sub_zero]
        exact hz i hiJ
      exact mul_nonneg hg hd

/-- When `J` is a safe relaxing set (`x⋆_J > 0`), solving `(P)` is equivalent to solving the
partially unconstrained problem minimizing `P(x)` subject only to `x_{Jᶜ} ≥ 0`. -/
theorem isRelaxedPrimalMinimizer_iff_eq_primalMinimizer (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {J : Finset n} (hJ : IsSafeRelaxingSet A y lam eps J)
    (x : EuclideanSpace ℝ n) :
    IsRelaxedPrimalMinimizer A y lam eps J x ↔ x = primalMinimizer A y lam eps := by
  let xOpt := primalMinimizer A y lam eps
  have hxOpt := isPrimalMinimizer_primalMinimizer A y hlam heps
  have hmin_of_compl : ∀ z : EuclideanSpace ℝ n, (∀ i ∉ J, 0 ≤ z i) →
      primalObj A y lam eps xOpt ≤ primalObj A y lam eps z := by
    intro z hz
    let d := z - xOpt
    obtain ⟨t₀, ht₀_pos, ht₀⟩ := exists_pos_forall_mem_nonneg J hJ d
    let t₁ := min t₀ 1
    have ht₁_pos : 0 < t₁ := lt_min ht₀_pos one_pos
    let L := ∑ i, (eps * xOpt i -
      ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ xOpt.ofLp)).ofLp) i - lam i)) * d i
    let Q := 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ d.ofLp)‖ ^ 2 + eps / 2 * ‖d‖ ^ 2
    have hQ : 0 ≤ Q := by positivity
    have hray : ∀ t ∈ Set.Ioc 0 t₁, 0 ≤ t * L + t ^ 2 * Q := by
      intro t ht
      have ht_nonneg : 0 ≤ xOpt + t • d := fun i ↦ by
        by_cases hiJ : i ∈ J
        · exact ht₀ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ i hiJ
        · have ht_le1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
          have h1 : 0 ≤ (1 - t) * xOpt i := mul_nonneg (sub_nonneg.mpr ht_le1) (hxOpt.1 i)
          have h2 : 0 ≤ t * z i := mul_nonneg ht.1.le (hz i hiJ)
          have hcomp : (xOpt + t • d) i = (1 - t) * xOpt i + t * z i := by
            simp [d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          change (0 : ℝ) ≤ (xOpt + t • d) i
          linarith
      have hP := hxOpt.2 (xOpt + t • d) ht_nonneg
      have hexp := primalObj_ray_expansion A y lam eps xOpt d t
      dsimp only [L, Q]
      linarith
    have hLQ := nonneg_of_quadratic_nonneg_on_Ioc ht₁_pos hQ hray
    have hexp1 := primalObj_ray_expansion A y lam eps xOpt d 1
    have hxd : xOpt + (1 : ℝ) • d = z := by simp [d]
    rw [hxd] at hexp1
    have hexp1_eq : primalObj A y lam eps z - primalObj A y lam eps xOpt = L + Q := by
      dsimp only [L, Q]
      linarith
    linarith
  have hxOpt_relaxed : IsRelaxedPrimalMinimizer A y lam eps J xOpt :=
    ⟨fun i _ ↦ hxOpt.1 i, hmin_of_compl⟩
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hxOpt_relaxed⟩
  have hP_le1 : primalObj A y lam eps xOpt ≤ primalObj A y lam eps x := hmin_of_compl x hx.1
  have hP_le2 : primalObj A y lam eps x ≤ primalObj A y lam eps xOpt :=
    hx.2 xOpt (fun i _ ↦ hxOpt.1 i)
  have hsub := primalObj_sub_eq A y lam eps xOpt x
  have hL_nonneg := kkt_grad_dot_nonneg A y hlam heps hJ hx.1
  have hdata_nonneg : 0 ≤ 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (x - xOpt).ofLp)‖ ^ 2 := by positivity
  have hnorm_le : eps / 2 * ‖x - xOpt‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq_nonneg : 0 ≤ ‖x - xOpt‖ ^ 2 := sq_nonneg _
  have hnorm_zero : ‖x - xOpt‖ ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))

end RelaxedPrimal

/-! ### 2. Closed-form relaxing operators, bilevel identity, and reduced problem -/

section ReducedProblemDefs

variable {m n : Type*} [Fintype m] [DecidableEq n]

/-- Regularized Gram matrix `H_J = A_Jᵀ A_J + ε I` on index subset `J`. -/
def relaxHessian (A : Matrix m n ℝ) (eps : ℝ) (J : Finset n) : Matrix ↥J ↥J ℝ :=
  (restrictCols A J)ᵀ * restrictCols A J + eps • (1 : Matrix ↥J ↥J ℝ)

/-- Definitional equation for `relaxHessian`. -/
theorem relaxHessian_def (A : Matrix m n ℝ) (eps : ℝ) (J : Finset n) :
    relaxHessian A eps J = (restrictCols A J)ᵀ * restrictCols A J + eps • (1 : Matrix ↥J ↥J ℝ) :=
  rfl

@[simp, grind =]
theorem relaxHessian_apply (A : Matrix m n ℝ) (eps : ℝ) (J : Finset n) :
    relaxHessian A eps J = (restrictCols A J)ᵀ * restrictCols A J + eps • (1 : Matrix ↥J ↥J ℝ) :=
  rfl

theorem posDef_relaxHessian (A : Matrix m n ℝ) {eps : ℝ} (heps : 0 < eps) (J : Finset n) :
    (relaxHessian A eps J).PosDef :=
  posDef_transpose_mul_self_add_smul_one (restrictCols A J) heps

/-- Relaxing coupling matrix `B = -(A_Jᵀ A_J + ε I)⁻¹ A_Jᵀ A_R`. -/
def relaxMat (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) : Matrix ↥J ↥R ℝ :=
  -(relaxHessian A eps J)⁻¹ * ((restrictCols A J)ᵀ * restrictCols A R)

/-- Definitional equation for `relaxMat`. -/
theorem relaxMat_def (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    relaxMat A eps J R = -(relaxHessian A eps J)⁻¹ * ((restrictCols A J)ᵀ * restrictCols A R) :=
  rfl

@[simp, grind =]
theorem relaxMat_apply (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    relaxMat A eps J R = -(relaxHessian A eps J)⁻¹ * ((restrictCols A J)ᵀ * restrictCols A R) :=
  rfl

/-- Relaxing offset vector `b = (A_Jᵀ A_J + ε I)⁻¹ (A_Jᵀ y - λ_J)`. -/
def relaxVec (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J : Finset n) : EuclideanSpace ℝ ↥J :=
  WithLp.toLp 2 ((relaxHessian A eps J)⁻¹ *ᵥ
    ((restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp))

/-- Definitional equation for `relaxVec`. -/
theorem relaxVec_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J : Finset n) :
    relaxVec A y lam eps J = WithLp.toLp 2 ((relaxHessian A eps J)⁻¹ *ᵥ
      ((restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp)) :=
  rfl

@[simp, grind =]
theorem relaxVec_ofLp (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J : Finset n) :
    (relaxVec A y lam eps J).ofLp = (relaxHessian A eps J)⁻¹ *ᵥ
      ((restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp) :=
  rfl

theorem relaxHessian_mul_relaxMat (A : Matrix m n ℝ) {eps : ℝ} (heps : 0 < eps)
    (J R : Finset n) :
    relaxHessian A eps J * relaxMat A eps J R =
      -((restrictCols A J)ᵀ * restrictCols A R) := by
  have hpos := posDef_relaxHessian A heps J
  let _ := hpos.isUnit.invertible
  rw [relaxMat_apply, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_inv_of_invertible, Matrix.one_mul]

theorem relaxHessian_mulVec_relaxVec (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : 0 < eps) (J : Finset n) :
    relaxHessian A eps J *ᵥ (relaxVec A y lam eps J).ofLp =
      (restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp := by
  have hpos := posDef_relaxHessian A heps J
  let _ := hpos.isUnit.invertible
  rw [relaxVec_ofLp, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]

/-- Reduced dictionary `A_r = A_R + A_J B`. -/
def reducedDict (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) : Matrix m ↥R ℝ :=
  restrictCols A R + restrictCols A J * relaxMat A eps J R

/-- Definitional equation for `reducedDict`. -/
theorem reducedDict_def (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    reducedDict A eps J R = restrictCols A R + restrictCols A J * relaxMat A eps J R :=
  rfl

@[simp, grind =]
theorem reducedDict_apply (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    reducedDict A eps J R = restrictCols A R + restrictCols A J * relaxMat A eps J R :=
  rfl

/-- Reduced linear penalty `λ_r = λ_R + Bᵀ (λ_J + ε b)`. -/
def reducedLam (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J R : Finset n) : EuclideanSpace ℝ ↥R :=
  restrictVec lam R +
    WithLp.toLp 2 ((relaxMat A eps J R)ᵀ *ᵥ
      ((restrictVec lam J).ofLp + eps • (relaxVec A y lam eps J).ofLp))

/-- Definitional equation for `reducedLam`. -/
theorem reducedLam_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J R : Finset n) :
    reducedLam A y lam eps J R = restrictVec lam R +
      WithLp.toLp 2 ((relaxMat A eps J R)ᵀ *ᵥ
        ((restrictVec lam J).ofLp + eps • (relaxVec A y lam eps J).ofLp)) :=
  rfl

@[simp, grind =]
theorem reducedLam_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J R : Finset n) :
    reducedLam A y lam eps J R = restrictVec lam R +
      WithLp.toLp 2 ((relaxMat A eps J R)ᵀ *ᵥ
        ((restrictVec lam J).ofLp + eps • (relaxVec A y lam eps J).ofLp)) :=
  rfl

/-- Reduced observation vector `y_r = y - A_J b`. -/
def reducedObs (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J : Finset n) : EuclideanSpace ℝ m :=
  y - WithLp.toLp 2 (restrictCols A J *ᵥ (relaxVec A y lam eps J).ofLp)

/-- Definitional equation for `reducedObs`. -/
theorem reducedObs_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J : Finset n) :
    reducedObs A y lam eps J =
      y - WithLp.toLp 2 (restrictCols A J *ᵥ (relaxVec A y lam eps J).ofLp) :=
  rfl

@[simp, grind =]
theorem reducedObs_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (J : Finset n) :
    reducedObs A y lam eps J =
      y - WithLp.toLp 2 (restrictCols A J *ᵥ (relaxVec A y lam eps J).ofLp) :=
  rfl

/-- Reduced positive-definite metric matrix `M = I + Bᵀ B`. -/
def reducedMetric (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) : Matrix ↥R ↥R ℝ :=
  (1 : Matrix ↥R ↥R ℝ) + (relaxMat A eps J R)ᵀ * relaxMat A eps J R

/-- Definitional equation for `reducedMetric`. -/
theorem reducedMetric_def (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    reducedMetric A eps J R =
      (1 : Matrix ↥R ↥R ℝ) + (relaxMat A eps J R)ᵀ * relaxMat A eps J R :=
  rfl

@[simp, grind =]
theorem reducedMetric_apply (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    reducedMetric A eps J R =
      (1 : Matrix ↥R ↥R ℝ) + (relaxMat A eps J R)ᵀ * relaxMat A eps J R :=
  rfl

theorem posDef_reducedMetric (A : Matrix m n ℝ) (eps : ℝ) (J R : Finset n) :
    (reducedMetric A eps J R).PosDef :=
  posDef_one_add_transpose_mul_self (relaxMat A eps J R)

end ReducedProblemDefs

section BlockLiftDefs

variable {n : Type*} [DecidableEq n]

/-- Block lifting of `x_J` on `J` and `x_R` on `R` (with `0` outside `J ∪ R`) into `ℝ^n`. -/
def blockLift (J R : Finset n) (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i ↦
    if hJ : i ∈ J then xJ ⟨i, hJ⟩
    else if hR : i ∈ R then xR ⟨i, hR⟩
    else 0

/-- Definitional equation for `blockLift`. -/
theorem blockLift_def (J R : Finset n) (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    blockLift J R xJ xR = WithLp.toLp 2 fun i ↦
      if hJ : i ∈ J then xJ ⟨i, hJ⟩
      else if hR : i ∈ R then xR ⟨i, hR⟩
      else 0 :=
  rfl

@[simp, grind =]
theorem blockLift_apply_mem_left {J R : Finset n} (xJ : EuclideanSpace ℝ ↥J)
    (xR : EuclideanSpace ℝ ↥R) {i : n} (hi : i ∈ J) :
    blockLift J R xJ xR i = xJ ⟨i, hi⟩ := by
  simp [blockLift, hi]

@[simp, grind =]
theorem blockLift_apply_mem_right {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) {i : n} (hi : i ∈ R) :
    blockLift J R xJ xR i = xR ⟨i, hi⟩ := by
  have hiJ : i ∉ J := Finset.disjoint_right.mp hJR hi
  simp [blockLift, hiJ, hi]

@[simp, grind =]
theorem blockLift_apply_notMem {J R : Finset n} (xJ : EuclideanSpace ℝ ↥J)
    (xR : EuclideanSpace ℝ ↥R) {i : n} (hiJ : i ∉ J) (hiR : i ∉ R) :
    blockLift J R xJ xR i = 0 := by
  simp [blockLift, hiJ, hiR]

@[simp]
theorem restrictVec_blockLift_left (J R : Finset n) (xJ : EuclideanSpace ℝ ↥J)
    (xR : EuclideanSpace ℝ ↥R) :
    restrictVec (blockLift J R xJ xR) J = xJ := by
  ext ⟨i, hi⟩
  simp [hi]

@[simp]
theorem restrictVec_blockLift_right {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    restrictVec (blockLift J R xJ xR) R = xR := by
  ext ⟨i, hi⟩
  simp [blockLift_apply_mem_right hJR xJ xR hi]

theorem blockLift_restrictVec_of_zero {J R : Finset n} (hJR : Disjoint J R)
    {x : EuclideanSpace ℝ n} (hzero : ∀ i, i ∉ J → i ∉ R → x i = 0) :
    blockLift J R (restrictVec x J) (restrictVec x R) = x := by
  ext i
  by_cases hiJ : i ∈ J
  · simp [hiJ]
  · by_cases hiR : i ∈ R
    · simp [blockLift_apply_mem_right hJR _ _ hiR]
    · simp [hiJ, hiR, hzero i hiJ hiR]

end BlockLiftDefs

section ReducedProblem

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq n] in
private lemma sum_disjoint_union (J R : Finset n) (hJR : Disjoint J R) (f : n → ℝ)
    (hf : ∀ i, i ∉ J → i ∉ R → f i = 0) :
    ∑ i : n, f i = (∑ j : ↥J, f j.1) + ∑ r : ↥R, f r.1 := by
  classical
  have hsub : ∑ i : n, f i = ∑ i ∈ J ∪ R, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ J ∪ R)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ J ∪ R), f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hmem := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_union, not_or] at hmem
        exact hf i hmem.1 hmem.2
    rw [hzero, add_zero]
    congr 1
    ext i
    simp
  rw [hsub, Finset.sum_union hJR, ← Finset.sum_attach J f, ← Finset.sum_attach R f]
  rfl

omit [Fintype m] in
private lemma mulVec_blockLift (A : Matrix m n ℝ) {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    A *ᵥ (blockLift J R xJ xR).ofLp =
      restrictCols A J *ᵥ xJ.ofLp + restrictCols A R *ᵥ xR.ofLp := by
  ext k
  simp only [mulVec, dotProduct, Pi.add_apply, restrictCols_apply]
  refine sum_disjoint_union J R hJR (fun i ↦ A k i * blockLift J R xJ xR i) ?_ |>.trans ?_
  · intro i hiJ hiR
    simp [hiJ, hiR]
  · congr 1
    · refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [hj]
    · refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
      simp [blockLift_apply_mem_right hJR xJ xR hr]

omit [Fintype m] in
private lemma inner_blockLift (lam : EuclideanSpace ℝ n) {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    inner ℝ lam (blockLift J R xJ xR) =
      inner ℝ (restrictVec lam J) xJ + inner ℝ (restrictVec lam R) xR := by
  simp only [inner_eq_sum, restrictVec_apply]
  refine sum_disjoint_union J R hJR (fun i ↦ lam i * blockLift J R xJ xR i) ?_ |>.trans ?_
  · intro i hiJ hiR
    simp [hiJ, hiR]
  · congr 1
    · refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [hj]
    · refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
      simp [blockLift_apply_mem_right hJR xJ xR hr]

omit [Fintype m] in
private lemma norm_sq_blockLift {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    ‖blockLift J R xJ xR‖ ^ 2 = ‖xJ‖ ^ 2 + ‖xR‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  refine sum_disjoint_union J R hJR (fun i ↦ (blockLift J R xJ xR i) ^ 2) ?_ |>.trans ?_
  · intro i hiJ hiR
    simp [hiJ, hiR]
  · congr 1
    · refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [hj]
    · refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
      simp [blockLift_apply_mem_right hJR xJ xR hr]

/-- Exact bilevel quadratic decomposition of `primalObj A y lam eps` on `blockLift J R xJ xR`
for any disjoint `J, R : Finset n` and `0 < ε`. -/
theorem primalObj_blockLift_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : 0 < eps) {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    let B := relaxMat A eps J R
    let b := relaxVec A y lam eps J
    let z := xJ - (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b)
    primalObj A y lam eps (blockLift J R xJ xR) =
      weightedPrimalObj (reducedDict A eps J R) (reducedObs A y lam eps J)
        (reducedLam A y lam eps J R) eps (reducedMetric A eps J R) xR +
      (inner ℝ (restrictVec lam J) b + eps / 2 * ‖b‖ ^ 2) +
      (1 / 2 * ‖WithLp.toLp 2 (restrictCols A J *ᵥ z.ofLp)‖ ^ 2 + eps / 2 * ‖z‖ ^ 2) := by
  intro B b z
  let AJ := restrictCols A J
  let AR := restrictCols A R
  let lamJ := restrictVec lam J
  let lamR := restrictVec lam R
  let Ar := reducedDict A eps J R
  let lamr := reducedLam A y lam eps J R
  let yr := reducedObs A y lam eps J
  let M := reducedMetric A eps J R
  let bVec : EuclideanSpace ℝ ↥J := WithLp.toLp 2 (B *ᵥ xR.ofLp) + b
  have hxJ : xJ = bVec + z := (add_sub_cancel bVec xJ).symm
  have hres :
      y - WithLp.toLp 2 (A *ᵥ (blockLift J R xJ xR).ofLp) =
        (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)) - WithLp.toLp 2 (AJ *ᵥ z.ofLp) := by
    ext k
    have hmul := congr_fun (mulVec_blockLift A hJR xJ xR) k
    have hxJ_k : xJ = bVec + z := hxJ
    simp only [PiLp.sub_apply, Pi.add_apply] at hmul ⊢
    rw [hmul]
    have hAJ : (AJ *ᵥ xJ.ofLp) k =
        (AJ *ᵥ b.ofLp) k + ((AJ * B) *ᵥ xR.ofLp) k + (AJ *ᵥ z.ofLp) k := by
      rw [hxJ_k]
      change (AJ *ᵥ ((WithLp.toLp 2 (B *ᵥ xR.ofLp) + b) + z).ofLp) k = _
      rw [WithLp.ofLp_add, WithLp.ofLp_add, mulVec_add, mulVec_add, ← mulVec_mulVec]
      simp only [Pi.add_apply]
      ring
    have hAr : (Ar *ᵥ xR.ofLp) k = (AR *ᵥ xR.ofLp) k + ((AJ * B) *ᵥ xR.ofLp) k := by
      simp [Ar, AR, AJ, B, reducedDict_apply, add_mulVec]
    simp only [yr, reducedObs_apply, PiLp.sub_apply]
    linarith
  have hnorm_res :
      ‖y - WithLp.toLp 2 (A *ᵥ (blockLift J R xJ xR).ofLp)‖ ^ 2 =
        ‖yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 (AJ *ᵥ z.ofLp)‖ ^ 2 -
          2 * inner ℝ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)) (WithLp.toLp 2 (AJ *ᵥ z.ofLp)) := by
    rw [hres, norm_sub_sq_real]
    ring
  have hnorm_bVec :
      ‖bVec‖ ^ 2 = ‖WithLp.toLp 2 (B *ᵥ xR.ofLp)‖ ^ 2 + ‖b‖ ^ 2 +
        2 * dotProduct (Bᵀ *ᵥ b.ofLp) xR.ofLp := by
    have h1 : ‖bVec‖ ^ 2 = ‖WithLp.toLp 2 (B *ᵥ xR.ofLp)‖ ^ 2 + ‖b‖ ^ 2 +
        2 * inner ℝ (WithLp.toLp 2 (B *ᵥ xR.ofLp)) b := by
      rw [norm_add_sq_real]
      ring
    have h2 : inner ℝ (WithLp.toLp 2 (B *ᵥ xR.ofLp)) b = dotProduct (Bᵀ *ᵥ b.ofLp) xR.ofLp := by
      rw [inner_eq_sum, dotProduct]
      simp only [mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [transpose_apply]
      ring
    rw [h1, h2]
  have hnorm_xJ : ‖xJ‖ ^ 2 = ‖bVec‖ ^ 2 + ‖z‖ ^ 2 + 2 * inner ℝ bVec z := by
    rw [hxJ, norm_add_sq_real]
    ring
  have hcross_z :
      -inner ℝ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)) (WithLp.toLp 2 (AJ *ᵥ z.ofLp)) +
        inner ℝ lamJ z + eps * inner ℝ bVec z = 0 := by
    have hadj : inner ℝ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)) (WithLp.toLp 2 (AJ *ᵥ z.ofLp)) =
        dotProduct (AJᵀ *ᵥ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp) z.ofLp := by
      rw [inner_eq_sum, dotProduct]
      simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [transpose_apply]
      ring
    have hgrad_zero :
        -AJᵀ *ᵥ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp + lamJ.ofLp + eps • bVec.ofLp = 0 := by
      have hH_B := relaxHessian_mul_relaxMat A heps J R
      have hH_b := relaxHessian_mulVec_relaxVec A y lam heps J
      ext j
      have h1 := congr_fun hH_b j
      rw [relaxHessian_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hH_B
      have h2 := congr_fun (congrArg (fun M ↦ M *ᵥ xR.ofLp) hH_B) j
      simp only [relaxHessian_apply, add_mulVec, smul_mulVec, one_mulVec,
        neg_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h2
      rw [← mulVec_mulVec] at h1
      have h2_assoc :
          (AJᵀ *ᵥ (AJ *ᵥ (B *ᵥ xR.ofLp))) j + eps * (B *ᵥ xR.ofLp) j =
            -(AJᵀ *ᵥ (AR *ᵥ xR.ofLp)) j := by
        simpa only [AJ, AR, B, ← mulVec_mulVec] using h2
      have hyr_eq :
          (AJᵀ *ᵥ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp) j =
            (AJᵀ *ᵥ y.ofLp) j - (AJᵀ *ᵥ (AJ *ᵥ b.ofLp)) j -
              (AJᵀ *ᵥ (AR *ᵥ xR.ofLp)) j - (AJᵀ *ᵥ (AJ *ᵥ (B *ᵥ xR.ofLp))) j := by
        have hyr_ofLp :
            (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp =
              y.ofLp - AJ *ᵥ b.ofLp - AR *ᵥ xR.ofLp - AJ *ᵥ (B *ᵥ xR.ofLp) := by
          ext k
          simp only [yr, Ar, AJ, AR, B, reducedObs_apply, reducedDict_apply, PiLp.sub_apply,
            add_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
          ring
        rw [hyr_ofLp, mulVec_sub, mulVec_sub, mulVec_sub]
        simp only [Pi.sub_apply]
      simp only [Pi.add_apply, neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, bVec, WithLp.ofLp_add, Pi.sub_apply, AJ, lamJ, B, b] at h1 h2_assoc hyr_eq ⊢
      linarith
    have hsum :
        -inner ℝ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)) (WithLp.toLp 2 (AJ *ᵥ z.ofLp)) +
          inner ℝ lamJ z + eps * inner ℝ bVec z =
          dotProduct (-AJᵀ *ᵥ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp + lamJ.ofLp +
            eps • bVec.ofLp) z.ofLp := by
      rw [hadj]
      simp only [dotProduct, inner_eq_sum, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, neg_mulVec, Pi.neg_apply]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, hgrad_zero, zero_dotProduct]
  have hlamr :
      inner ℝ lamr xR =
        inner ℝ lamR xR + dotProduct (Bᵀ *ᵥ lamJ.ofLp) xR.ofLp +
          eps * dotProduct (Bᵀ *ᵥ b.ofLp) xR.ofLp := by
    simp only [lamr, reducedLam_apply, inner_add_left, inner_eq_sum, dotProduct, mulVec_add,
      mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hM_norm :
      weightedNormSq M xR = ‖xR‖ ^ 2 + ‖WithLp.toLp 2 (B *ᵥ xR.ofLp)‖ ^ 2 := by
    dsimp only [M, B]
    rw [reducedMetric_apply]
    exact weightedNormSq_one_add_transpose_mul_self (relaxMat A eps J R) xR
  have hinner_bVec : inner ℝ lamJ bVec = inner ℝ lamJ b + dotProduct (Bᵀ *ᵥ lamJ.ofLp) xR.ofLp := by
    have h1 : inner ℝ lamJ bVec = inner ℝ lamJ (WithLp.toLp 2 (B *ᵥ xR.ofLp)) + inner ℝ lamJ b := by
      simp [bVec, inner_add_right]
    have h2 :
        inner ℝ lamJ (WithLp.toLp 2 (B *ᵥ xR.ofLp)) = dotProduct (Bᵀ *ᵥ lamJ.ofLp) xR.ofLp := by
      rw [inner_eq_sum, dotProduct]
      simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [transpose_apply]
      ring
    rw [h1, h2, add_comm]
  have hcross_z' :
      -inner ℝ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)) (WithLp.toLp 2 (AJ *ᵥ z.ofLp)) +
        inner ℝ lamJ z + eps * inner ℝ bVec z = 0 := hcross_z
  rw [primalObj_apply, weightedPrimalObj_apply, hnorm_res,
    inner_blockLift lam hJR, norm_sq_blockLift hJR, hnorm_xJ, hnorm_bVec,
    hM_norm, hlamr, hxJ, inner_add_right, hinner_bVec]
  dsimp only [yr, Ar, lamr, M, b, AJ, lamJ, lamR, B] at hcross_z' ⊢
  linarith [hcross_z']

/-- Inner minimization over unconstrained `x_J` for fixed `x_R`: `P(blockLift J R (B x_R + b) x_R)
≤ P(blockLift J R x_J x_R)`, with equality iff `x_J = B x_R + b`. -/
theorem inner_min_relax (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : 0 < eps) {J R : Finset n} (hJR : Disjoint J R)
    (xJ : EuclideanSpace ℝ ↥J) (xR : EuclideanSpace ℝ ↥R) :
    let B := relaxMat A eps J R
    let b := relaxVec A y lam eps J
    primalObj A y lam eps (blockLift J R (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b) xR) ≤
      primalObj A y lam eps (blockLift J R xJ xR) ∧
    (primalObj A y lam eps (blockLift J R (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b) xR) =
      primalObj A y lam eps (blockLift J R xJ xR) ↔
        xJ = WithLp.toLp 2 (B *ᵥ xR.ofLp) + b) := by
  intro B b
  have h1 := primalObj_blockLift_eq A y lam heps hJR (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b) xR
  have h2 := primalObj_blockLift_eq A y lam heps hJR xJ xR
  dsimp only [B, b] at h1
  simp only [sub_self, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1
  let z := xJ - (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b)
  have hquad_nonneg :
      0 ≤ 1 / 2 * ‖WithLp.toLp 2 (restrictCols A J *ᵥ z.ofLp)‖ ^ 2 + eps / 2 * ‖z‖ ^ 2 := by
    positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by simp [heq]⟩⟩
  have hzero :
      1 / 2 * ‖WithLp.toLp 2 (restrictCols A J *ᵥ z.ofLp)‖ ^ 2 + eps / 2 * ‖z‖ ^ 2 = 0 := by
    linarith
  have h1_nonneg : 0 ≤ 1 / 2 * ‖WithLp.toLp 2 (restrictCols A J *ᵥ z.ofLp)‖ ^ 2 := by positivity
  have hnorm_le : eps / 2 * ‖z‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Closed-form affine coupling `x⋆_J = B x⋆_R + b` satisfied by the primal minimizer whenever
`J` is a safe relaxing set and `x⋆` vanishes outside `J ∪ R`. -/
theorem primalMinimizer_block_coupling (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {J R : Finset n} (hJR : Disjoint J R) (hJ : IsSafeRelaxingSet A y lam eps J)
    (hzero : ∀ i, i ∉ J → i ∉ R → primalMinimizer A y lam eps i = 0) :
    restrictVec (primalMinimizer A y lam eps) J =
      WithLp.toLp 2 (relaxMat A eps J R *ᵥ (restrictVec (primalMinimizer A y lam eps) R).ofLp) +
        relaxVec A y lam eps J := by
  let xOpt := primalMinimizer A y lam eps
  let uOpt := dualMaximizer A y lam eps
  let xJ := restrictVec xOpt J
  let xR := restrictVec xOpt R
  have hx_eq : xOpt = blockLift J R xJ xR :=
    (blockLift_restrictVec_of_zero hJR hzero).symm
  have hAx : A *ᵥ xOpt.ofLp = restrictCols A J *ᵥ xJ.ofLp + restrictCols A R *ᵥ xR.ofLp := by
    conv_lhs => rw [hx_eq]
    exact mulVec_blockLift A hJR xJ xR
  have hkkt := primalMinimizer_eq_posPart A y hlam heps
  have hsys :
      relaxHessian A eps J *ᵥ xJ.ofLp =
        -((restrictCols A J)ᵀ * restrictCols A R) *ᵥ xR.ofLp +
          ((restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp) := by
    ext j
    have hj_pos : 0 < xOpt j.1 := hJ j.1 j.2
    have hkkt_j : xOpt j.1 = 1 / eps * max ((Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1) 0 := by
      simpa [xOpt, uOpt] using congr_fun (congrArg WithLp.ofLp hkkt) j.1
    have hdiff_pos : 0 < (Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1 := by
      by_contra hle
      rw [max_eq_right (not_lt.mp hle), mul_zero] at hkkt_j
      linarith
    have heps_eq : eps * xOpt j.1 = (Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1 := by
      rw [hkkt_j, max_eq_left hdiff_pos.le]
      field_simp [heps.ne']
    have hu_ofLp :
        uOpt.ofLp = y.ofLp - (restrictCols A J *ᵥ xJ.ofLp + restrictCols A R *ᵥ xR.ofLp) := by
      change (y - WithLp.toLp 2 (A *ᵥ xOpt.ofLp)).ofLp =
        y.ofLp - (restrictCols A J *ᵥ xJ.ofLp + restrictCols A R *ᵥ xR.ofLp)
      rw [hAx]
      rfl
    have hu_j :
        (Aᵀ *ᵥ uOpt.ofLp) j.1 =
          ((restrictCols A J)ᵀ *ᵥ y.ofLp) j -
            (((restrictCols A J)ᵀ * restrictCols A J) *ᵥ xJ.ofLp) j -
            (((restrictCols A J)ᵀ * restrictCols A R) *ᵥ xR.ofLp) j := by
      have htrans : (Aᵀ *ᵥ uOpt.ofLp) j.1 = ((restrictCols A J)ᵀ *ᵥ uOpt.ofLp) j := rfl
      rw [htrans, hu_ofLp, mulVec_sub, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    simp only [relaxHessian_apply, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, neg_mulVec, Pi.neg_apply, Pi.sub_apply, xJ,
      restrictVec_apply]
    linarith
  have hpos := posDef_relaxHessian A heps J
  let _ := hpos.isUnit.invertible
  have hmul_eq :
      (relaxHessian A eps J)⁻¹ *ᵥ (relaxHessian A eps J *ᵥ xJ.ofLp) =
        (relaxHessian A eps J)⁻¹ *ᵥ
          (-((restrictCols A J)ᵀ * restrictCols A R) *ᵥ xR.ofLp +
            ((restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp)) :=
    congrArg ((relaxHessian A eps J)⁻¹ *ᵥ ·) hsys
  rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec, mulVec_add,
    neg_mulVec, mulVec_neg] at hmul_eq
  ext j
  have hcomp := congr_fun hmul_eq j
  dsimp only [xJ, xR] at hcomp
  simpa only [PiLp.add_apply, Pi.add_apply, Pi.neg_apply, relaxMat_apply, relaxVec_ofLp,
    ← mulVec_mulVec, neg_mulVec] using hcomp

/-- Reduced weighted subproblem characterization on `R` for any disjoint safe relaxing set `J`
and remaining set `R` such that `x⋆` vanishes outside `J ∪ R`. -/
theorem reduced_minimizer_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {J R : Finset n} (hJR : Disjoint J R) (hJ : IsSafeRelaxingSet A y lam eps J)
    (hzero : ∀ i, i ∉ J → i ∉ R → primalMinimizer A y lam eps i = 0) :
    restrictVec (primalMinimizer A y lam eps) R =
      weightedPrimalMinimizer (reducedDict A eps J R) (reducedObs A y lam eps J)
        (reducedLam A y lam eps J R) eps (reducedMetric A eps J R) := by
  let xOpt := primalMinimizer A y lam eps
  let xJ := restrictVec xOpt J
  let xR := restrictVec xOpt R
  let B := relaxMat A eps J R
  let b := relaxVec A y lam eps J
  let Ar := reducedDict A eps J R
  let yr := reducedObs A y lam eps J
  let lamr := reducedLam A y lam eps J R
  let M := reducedMetric A eps J R
  have hM : M.PosDef := posDef_reducedMetric A eps J R
  have hx_eq : xOpt = blockLift J R xJ xR := (blockLift_restrictVec_of_zero hJR hzero).symm
  have hcoup : xJ = WithLp.toLp 2 (B *ᵥ xR.ofLp) + b :=
    primalMinimizer_block_coupling A y hlam heps hJR hJ hzero
  refine (eq_weightedPrimalMinimizer_iff Ar yr lamr heps hM).mp ⟨?_, fun zr hzr ↦ ?_⟩
  · exact fun ⟨r, _⟩ ↦ primalMinimizer_nonneg A y lam eps r
  · let d := zr - xR
    let xJt : ℝ → EuclideanSpace ℝ ↥J := fun t ↦ xJ + t • WithLp.toLp 2 (B *ᵥ d.ofLp)
    have hJ_pos : ∀ j ∈ Finset.univ, 0 < xJ j := fun ⟨j, hj⟩ _ ↦ hJ j hj
    obtain ⟨t₀, ht₀_pos, ht₀⟩ :=
      exists_pos_forall_mem_nonneg Finset.univ hJ_pos (WithLp.toLp 2 (B *ᵥ d.ofLp))
    let t₁ := min t₀ 1
    have ht₁_pos : 0 < t₁ := lt_min ht₀_pos one_pos
    let L := ∑ r, (eps * (M *ᵥ xR.ofLp) r -
      ((Arᵀ *ᵥ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp) r - lamr r)) * d r
    let Q := 1 / 2 * ‖WithLp.toLp 2 (Ar *ᵥ d.ofLp)‖ ^ 2 + eps / 2 * weightedNormSq M d
    have hQ : 0 ≤ Q := by
      have h1 : 0 ≤ 1 / 2 * ‖WithLp.toLp 2 (Ar *ᵥ d.ofLp)‖ ^ 2 := by positivity
      have h2 : 0 ≤ eps / 2 * weightedNormSq M d :=
        mul_nonneg (by positivity) (weightedNormSq_nonneg hM d)
      dsimp only [Q]
      linarith
    have hray : ∀ t ∈ Set.Ioc 0 t₁, 0 ≤ t * L + t ^ 2 * Q := by
      intro t ht
      let xRt := xR + t • d
      have hxJt_coup : xJt t = WithLp.toLp 2 (B *ᵥ xRt.ofLp) + b := by
        ext j
        have hc_j := congr_fun (congrArg WithLp.ofLp hcoup) j
        simp only [xJt, xRt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc_j ⊢
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hlift_nonneg : 0 ≤ blockLift J R (xJt t) xRt := fun i ↦ by
        change (0 : ℝ) ≤ blockLift J R (xJt t) xRt i
        by_cases hiJ : i ∈ J
        · rw [blockLift_apply_mem_left _ _ hiJ]
          exact ht₀ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ ⟨i, hiJ⟩ (Finset.mem_univ _)
        · by_cases hiR : i ∈ R
          · rw [blockLift_apply_mem_right hJR _ _ hiR]
            have ht_le1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
            have h1 : 0 ≤ (1 - t) * xR ⟨i, hiR⟩ :=
              mul_nonneg (sub_nonneg.mpr ht_le1) (primalMinimizer_nonneg A y lam eps i)
            have h2 : 0 ≤ t * zr ⟨i, hiR⟩ := mul_nonneg ht.1.le (hzr ⟨i, hiR⟩)
            have hcomp : xRt ⟨i, hiR⟩ = (1 - t) * xR ⟨i, hiR⟩ + t * zr ⟨i, hiR⟩ := by
              simp [xRt, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            linarith
          · rw [blockLift_apply_notMem _ _ hiJ hiR]
      have hP_le : primalObj A y lam eps xOpt ≤
          primalObj A y lam eps (blockLift J R (xJt t) xRt) :=
        (isPrimalMinimizer_primalMinimizer A y hlam heps).2 _ hlift_nonneg
      have hdecomp_opt := primalObj_blockLift_eq A y lam heps hJR xJ xR
      have hdecomp_t := primalObj_blockLift_eq A y lam heps hJR (xJt t) xRt
      have hz_opt : xJ - (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b) = 0 := sub_eq_zero.mpr hcoup
      have hz_t : xJt t - (WithLp.toLp 2 (B *ᵥ xRt.ofLp) + b) = 0 := sub_eq_zero.mpr hxJt_coup
      rw [← hx_eq] at hdecomp_opt
      have hzero_ofLp : (0 : EuclideanSpace ℝ ↥J).ofLp = 0 := rfl
      have h0J : ‖(0 : EuclideanSpace ℝ ↥J)‖ = 0 := norm_zero
      have h0m : ‖(0 : EuclideanSpace ℝ m)‖ = 0 := norm_zero
      have hdecomp_opt' :
          primalObj A y lam eps xOpt =
            weightedPrimalObj Ar yr lamr eps M xR +
              (inner ℝ (restrictVec lam J) b + eps / 2 * ‖b‖ ^ 2) := by
        rw [hdecomp_opt]
        change weightedPrimalObj Ar yr lamr eps M xR +
            (inner ℝ (restrictVec lam J) b + eps / 2 * ‖b‖ ^ 2) +
            (1 / 2 * ‖WithLp.toLp 2 (restrictCols A J *ᵥ
              (xJ - (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b)).ofLp)‖ ^ 2 +
              eps / 2 * ‖xJ - (WithLp.toLp 2 (B *ᵥ xR.ofLp) + b)‖ ^ 2) = _
        rw [hz_opt, hzero_ofLp, mulVec_zero, WithLp.toLp_zero, h0m, h0J]
        ring
      have hdecomp_t' :
          primalObj A y lam eps (blockLift J R (xJt t) xRt) =
            weightedPrimalObj Ar yr lamr eps M xRt +
              (inner ℝ (restrictVec lam J) b + eps / 2 * ‖b‖ ^ 2) := by
        rw [hdecomp_t]
        change weightedPrimalObj Ar yr lamr eps M xRt +
            (inner ℝ (restrictVec lam J) b + eps / 2 * ‖b‖ ^ 2) +
            (1 / 2 * ‖WithLp.toLp 2 (restrictCols A J *ᵥ
              (xJt t - (WithLp.toLp 2 (B *ᵥ xRt.ofLp) + b)).ofLp)‖ ^ 2 +
              eps / 2 * ‖xJt t - (WithLp.toLp 2 (B *ᵥ xRt.ofLp) + b)‖ ^ 2) = _
        rw [hz_t, hzero_ofLp, mulVec_zero, WithLp.toLp_zero, h0m, h0J]
        ring
      have hPr_le : weightedPrimalObj Ar yr lamr eps M xR ≤
          weightedPrimalObj Ar yr lamr eps M xRt := by
        linarith
      have hsub := weightedPrimalObj_sub_eq Ar yr lamr eps hM.isHermitian xR xRt
      have hdiff : xRt - xR = t • d := add_sub_cancel_left xR (t • d)
      rw [hdiff] at hsub
      have hmul : WithLp.toLp 2 (Ar *ᵥ (t • d).ofLp) = t • WithLp.toLp 2 (Ar *ᵥ d.ofLp) := by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
      rw [hmul, norm_smul, Real.norm_of_nonneg ht.1.le, weightedNormSq_smul] at hsub
      have hlin :
          ∑ r, (eps * (M *ᵥ xR.ofLp) r -
            ((Arᵀ *ᵥ (yr - WithLp.toLp 2 (Ar *ᵥ xR.ofLp)).ofLp) r - lamr r)) *
            (xRt.ofLp r - xR.ofLp r) = t * L := by
        dsimp only [L]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrx : xRt.ofLp r - xR.ofLp r = t * d.ofLp r := by
          simp [xRt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hrx]
        ring
      have hsub' :
          weightedPrimalObj Ar yr lamr eps M xRt - weightedPrimalObj Ar yr lamr eps M xR =
            1 / 2 * (t * ‖WithLp.toLp 2 (Ar *ᵥ d.ofLp)‖) ^ 2 +
              eps / 2 * (t ^ 2 * weightedNormSq M d) + t * L := by
        rw [hsub, hlin]
      have hquad_eq :
          1 / 2 * (t * ‖WithLp.toLp 2 (Ar *ᵥ d.ofLp)‖) ^ 2 +
            eps / 2 * (t ^ 2 * weightedNormSq M d) = t ^ 2 * Q := by
        simp only [Q]
        ring
      linarith
    have hLQ := nonneg_of_quadratic_nonneg_on_Ioc ht₁_pos hQ hray
    have hsub1 := weightedPrimalObj_sub_eq Ar yr lamr eps hM.isHermitian xR zr
    have hsub1_eq :
        weightedPrimalObj Ar yr lamr eps M zr - weightedPrimalObj Ar yr lamr eps M xR = Q + L := by
      rw [hsub1]
      have hdz : ∀ r, zr r - xR r = d r := fun r ↦ rfl
      simp only [L, Q, show zr - xR = d from rfl, hdz]
    change weightedPrimalObj Ar yr lamr eps M xR ≤ weightedPrimalObj Ar yr lamr eps M zr
    linarith

/-- Section 4 safe relaxing reduced problem: for any safe relaxing set `J`, `x⋆_{Jᶜ}` is the
unique minimizer of `weightedPrimalObj (reducedDict A eps J (Jᶜ)) (reducedObs A y lam eps J)
(reducedLam A y lam eps J (Jᶜ)) eps (reducedMetric A eps J (Jᶜ))`. -/
theorem relaxReduced_minimizer_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {J : Finset n} (hJ : IsSafeRelaxingSet A y lam eps J) :
    restrictVec (primalMinimizer A y lam eps) (Jᶜ) =
      weightedPrimalMinimizer (reducedDict A eps J (Jᶜ)) (reducedObs A y lam eps J)
        (reducedLam A y lam eps J (Jᶜ)) eps (reducedMetric A eps J (Jᶜ)) :=
  reduced_minimizer_eq A y hlam heps disjoint_compl_right hJ fun _ hiJ hiJc ↦
    (hiJc (Finset.mem_compl.mpr hiJ)).elim

/-- Section 4 affine coupling on `J`: `x⋆_J = B x⋆_{Jᶜ} + b`. -/
theorem primalMinimizer_relax_coupling (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {J : Finset n} (hJ : IsSafeRelaxingSet A y lam eps J) :
    restrictVec (primalMinimizer A y lam eps) J =
      WithLp.toLp 2 (relaxMat A eps J (Jᶜ) *ᵥ
        (restrictVec (primalMinimizer A y lam eps) (Jᶜ)).ofLp) +
        relaxVec A y lam eps J :=
  primalMinimizer_block_coupling A y hlam heps disjoint_compl_right hJ fun _ hiJ hiJc ↦
    (hiJc (Finset.mem_compl.mpr hiJ)).elim

end ReducedProblem

/-! ### 3. Ideal relaxing test and safe sphere relaxing rule -/

section RelaxingTest

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Ideal primal-dual relaxing equivalence:
`λ_l < ⟪a_l, u⋆⟫ ↔ 0 < x⋆_l`. -/
theorem ideal_relaxing_test_iff (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) (l : n) :
    lam l < inner ℝ (colAtom A l) (dualMaximizer A y lam eps) ↔
      0 < primalMinimizer A y lam eps l := by
  have hkkt := congr_fun (congrArg WithLp.ofLp (primalMinimizer_eq_posPart A y hlam heps)) l
  simp only [PiLp.smul_apply, PiLp.sub_apply, posPart_apply, smul_eq_mul,
    ← inner_colAtom_eq_transpose_mulVec] at hkkt
  rw [hkkt]
  have hinv_pos : 0 < (1 / eps) := by positivity
  constructor
  · intro hlt
    have hsub : 0 < inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l := by linarith
    rw [max_eq_left hsub.le]
    exact mul_pos hinv_pos hsub
  · intro hpos
    have hmax_pos : 0 < max (inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l) 0 := by
      by_contra hle
      have hmax0 : max (inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l) 0 = 0 :=
        le_antisymm (not_lt.mp hle) (le_max_right _ _)
      rw [hmax0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsub_pos : 0 < inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l := by
      rcases lt_or_ge 0 (inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l) with hlt | hle
      · exact hlt
      · rw [max_eq_right hle] at hmax_pos
        exact (lt_irrefl 0 hmax_pos).elim
    linarith

/-- Cauchy-Schwarz lower bound `⟪a, c⟫ - r ‖a‖₂ ≤ ⟪a, u⟫` for any `u ∈ S(c, r)`. -/
theorem sub_mul_norm_le_inner_of_mem_safeSphere {c u : EuclideanSpace ℝ m} {r : ℝ}
    (hu : u ∈ safeSphere c r) (a : EuclideanSpace ℝ m) :
    inner ℝ a c - r * ‖a‖ ≤ inner ℝ a u := by
  have hnorm : ‖u - c‖ ≤ r := mem_safeSphere_iff.mp hu
  have hcs : inner ℝ a (c - u) ≤ ‖a‖ * ‖c - u‖ := real_inner_le_norm a (c - u)
  have hnorm' : ‖c - u‖ ≤ r := by simpa [norm_sub_rev] using hnorm
  have hmul : ‖a‖ * ‖c - u‖ ≤ r * ‖a‖ := by
    rw [mul_comm r ‖a‖]
    exact mul_le_mul_of_nonneg_left hnorm' (norm_nonneg a)
  have hsub : inner ℝ a c - inner ℝ a u = inner ℝ a (c - u) := (inner_sub_right a c u).symm
  linarith

/-- Attainment of the lower bound `⟪a, u⟫ = ⟪a, c⟫ - r ‖a‖₂` on `S(c, r)` whenever `0 ≤ r`. -/
theorem exists_mem_safeSphere_inner_eq_sub (c : EuclideanSpace ℝ m) {r : ℝ} (hr : 0 ≤ r)
    (a : EuclideanSpace ℝ m) :
    ∃ u ∈ safeSphere c r, inner ℝ a u = inner ℝ a c - r * ‖a‖ := by
  by_cases ha : a = 0
  · refine ⟨c, mem_safeSphere_iff.mpr (by simpa using hr), ?_⟩
    simp [ha]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine ⟨c - (r / ‖a‖) • a, ?_, ?_⟩
    · rw [mem_safeSphere_iff, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr ha_pos.le), div_mul_cancel₀ _ ha_pos.ne']
    · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_pos.ne']

/-- Exact infimum of `u ↦ ⟪a, u⟫` over `S(c, r)` for `0 ≤ r`:
`inf_{u ∈ S(c, r)} ⟪a, u⟫ = ⟪a, c⟫ - r ‖a‖₂`. -/
theorem sInf_inner_safeSphere (c : EuclideanSpace ℝ m) {r : ℝ} (hr : 0 ≤ r)
    (a : EuclideanSpace ℝ m) :
    sInf ((fun u ↦ inner ℝ a u) '' safeSphere c r) = inner ℝ a c - r * ‖a‖ := by
  obtain ⟨u₀, hu₀, heq⟩ := exists_mem_safeSphere_inner_eq_sub c hr a
  refine le_antisymm (csInf_le ?_ ⟨u₀, hu₀, heq⟩) ?_
  · exact ⟨inner ℝ a c - r * ‖a‖, by
      rintro _ ⟨u, hu, rfl⟩
      exact sub_mul_norm_le_inner_of_mem_safeSphere hu a⟩
  · refine le_csInf ⟨inner ℝ a u₀, ⟨u₀, hu₀, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact sub_mul_norm_le_inner_of_mem_safeSphere hu a

omit [Fintype n] in
/-- Unit-atom specialization of the safe sphere infimum: when `‖a_l‖₂ = 1` and `0 ≤ r`,
`inf_{u ∈ S(c, r)} ⟪a_l, u⟫ = ⟪a_l, c⟫ - r`. -/
theorem sInf_inner_colAtom_safeSphere_unit (A : Matrix m n ℝ) (l : n)
    (ha : ‖colAtom A l‖ = 1) (c : EuclideanSpace ℝ m) {r : ℝ} (hr : 0 ≤ r) :
    sInf ((fun u ↦ inner ℝ (colAtom A l) u) '' safeSphere c r) =
      inner ℝ (colAtom A l) c - r := by
  rw [sInf_inner_safeSphere c hr (colAtom A l), ha, mul_one]

/-- General-norm safe sphere relaxing test: if `u⋆ ∈ S(c, r)` and
`λ_l < ⟪a_l, c⟫ - r ‖a_l‖₂`, then `0 < x⋆_l`. -/
theorem primalMinimizer_pos_of_safeSphere_relaxing_general (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) {l : n}
    (htest : lam l < inner ℝ (colAtom A l) c - r * ‖colAtom A l‖) :
    0 < primalMinimizer A y lam eps l := by
  have hlt : lam l < inner ℝ (colAtom A l) (dualMaximizer A y lam eps) :=
    htest.trans_le (sub_mul_norm_le_inner_of_mem_safeSphere hu (colAtom A l))
  exact (ideal_relaxing_test_iff A y hlam heps l).mp hlt

/-- Safe sphere relaxing test for normalized dictionary atoms (`‖a_l‖₂ = 1`):
if `u⋆ ∈ S(c, r)` and `λ_l < ⟪a_l, c⟫ - r`, then `0 < x⋆_l`. -/
theorem primalMinimizer_pos_of_safeSphere_relaxing (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) {l : n} (ha : ‖colAtom A l‖ = 1)
    (htest : lam l < inner ℝ (colAtom A l) c - r) :
    0 < primalMinimizer A y lam eps l :=
  primalMinimizer_pos_of_safeSphere_relaxing_general A y hlam heps hu
    (by simpa [ha] using htest)

/-- Index set identified by the normalized-atom safe sphere relaxing test:
`J(c, r) = {l | λ_l < ⟪a_l, c⟫ - r}`. -/
def relaxedSet (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) (c : EuclideanSpace ℝ m)
    (r : ℝ) : Finset n :=
  Finset.univ.filter fun l ↦ lam l < inner ℝ (colAtom A l) c - r

/-- Definitional equation for `relaxedSet`. -/
theorem relaxedSet_def (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) (c : EuclideanSpace ℝ m)
    (r : ℝ) :
    relaxedSet A lam c r = Finset.univ.filter fun l ↦ lam l < inner ℝ (colAtom A l) c - r :=
  rfl

@[simp, grind =]
theorem mem_relaxedSet_iff {A : Matrix m n ℝ} {lam : EuclideanSpace ℝ n}
    {c : EuclideanSpace ℝ m} {r : ℝ} {l : n} :
    l ∈ relaxedSet A lam c r ↔ lam l < inner ℝ (colAtom A l) c - r := by
  simp [relaxedSet]

/-- Safety of `relaxedSet A lam c r` when `u⋆ ∈ S(c, r)` and dictionary atoms are unit-norm. -/
theorem isSafeRelaxingSet_relaxedSet (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    (hunit : ∀ l : n, ‖colAtom A l‖ = 1) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) :
    IsSafeRelaxingSet A y lam eps (relaxedSet A lam c r) := by
  intro l hl
  exact primalMinimizer_pos_of_safeSphere_relaxing A y hlam heps hu (hunit l)
    (mem_relaxedSet_iff.mp hl)

end RelaxingTest

end Papers.arxiv_2110_07281
