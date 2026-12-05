module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12520.DiscretePlaneStrainFEM
public import Mathlib.Analysis.Matrix.Order

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Unconstrained Neumann $Q_1$ Phase-Field System and Alternating Minimization

Formalization of Section 4.2 (`\ref{Y3wM39}`, `\ref{kAEV6J}`, `eigenphase.tex`, lines 592--605)
of Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`) under standard Lean axioms:

1. **Unconstrained Neumann $P_1$/$Q_1$ phase-field operators (`NeumannP1`, `NeumannQ1`)**:
   mass and stiffness matrices `p1NeumannMass1D`, `p1NeumannStiffness1D`, `q1NeumannMass2D`,
   `q1NeumannStiffness2D`, the strictly positive definite unconstrained Neumann phase-field
   operator `q1NeumannPhaseFieldOperator`, and exact $Q_1$ element-integral identity
   `q1NeumannPhaseFieldInelasticEnergy_eq_integral`.
2. **Coupled 2D vector plane-strain $Q_1$ phase-field energy (`CoupledPhaseFieldQ1`)**:
   phase-field cell weight `phaseFieldCellWeight` ($v_h^2 + \eta$), pinned displacement stiffness
   `q1PhaseFieldDispStiffness` (`PosDef`), strain-energy-weighted phase-field mass
   `q1ElasticPhaseFieldMass` (`PosSemidef`), phase-field subproblem SPD operator
   `q1PhaseFieldSubproblemOperator` (`PosDef`), right-hand side `q1PhaseFieldSubproblemRhs`, exact
   coupled potential `discretePhaseFieldPotential` with Westergaard Neumann boundary traction work,
   and exact linear-system minimization equivalences for both the $u$-subproblem and $v$-subproblem.
3. **Crack initialization and explicit alternating minimization (`eigenphase.tex`, line 605)**:
   `crackInitialPhaseField`, explicit alternating SPD linear solves `alternatingMinDispSeq` and
   `alternatingMinPhaseSeq`, single-step descent `alternatingMinStep_descent`, monotone sequence
   descent `alternatingMinIter_antitone`, and an `m = 2` non-vacuity witness on `[-5/2, 5/2]^2`.

## Source correspondence

- `eigenphase.tex`, Section 4.2 (lines 592--605):
  - Eq. `\ref{kAEV6J}` & unconstrained Neumann $Q_1$ phase-field operator:
    `p1NeumannMass1D`, `p1NeumannStiffness1D`, `q1NeumannMass2D`, `q1NeumannStiffness2D`,
    `q1NeumannPhaseFieldOperator`, `posDef_q1NeumannPhaseFieldOperator`,
    `q1NeumannPhaseFieldInelasticEnergy`, `q1NeumannPhaseFieldInelasticEnergy_eq_integral`.
  - Eq. `\ref{Y3wM39}` & coupled plane-strain linear-system reductions (lines 594--605):
    `phaseFieldCellWeight`, `q1PhaseFieldDispStiffness`, `posDef_q1PhaseFieldDispStiffness`,
    `q1ElasticPhaseFieldMass`, `posSemidef_q1ElasticPhaseFieldMass`,
    `q1PhaseFieldSubproblemOperator`, `posDef_q1PhaseFieldSubproblemOperator`,
    `q1PhaseFieldSubproblemRhs`, `discretePhaseFieldPotential`,
    `isMinOn_discretePhaseFieldPotential_u_of_mulVec_eq`,
    `isMinOn_discretePhaseFieldPotential_v_of_mulVec_eq`.
  - Crack initialization & alternating minimization (line 605):
    `crackInitialPhaseField`, `alternatingMinStep`, `alternatingMinDispSeq`,
    `alternatingMinPhaseSeq`, `alternatingMinStep_descent`, `alternatingMinIter_antitone`,
    `discretePhaseField_neumann_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Matrix Set intervalIntegral
open scoped Kronecker Matrix

private noncomputable abbrev nd (x₀ h : ℝ) (k : ℕ) : ℝ := Matrix.gridNode1D x₀ h k
private abbrev seg (x₀ h : ℝ) (k : ℕ) : Set ℝ := Icc (nd x₀ h k) (nd x₀ h (k + 1))
private abbrev box (x₀ h : ℝ) (k l : ℕ) : Set (ℝ × ℝ) := seg x₀ h k ×ˢ seg x₀ h l

section Helpers

private lemma cont_finset_sum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} [TopologicalSpace α]
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by fun_prop

private lemma int_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  suffices ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) MeasureTheory.volume a b ∧
        (∫ x in a..b, ∑ i ∈ t, f i x) = ∑ i ∈ t, ∫ x in a..b, f i x from (this s hf).2
  intro t; induction t using Finset.induction_on with
  | empty => intro _; exact ⟨by simp, by simp⟩
  | insert i t hi ih =>
    intro ht; obtain ⟨h1, h2⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    have hi' := ht i (Finset.mem_insert_self _ _)
    simp_rw [Finset.sum_insert hi]; exact ⟨hi'.add h1, (integral_add hi' h1).trans (by rw [h2])⟩

private lemma int_lin3 {f g k : ℝ → ℝ} (c₁ c₂ c₃ a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    (∫ t in a..b, (c₁ * f t + (c₂ * g t + c₃ * k t))) =
      c₁ * (∫ t in a..b, f t) + (c₂ * (∫ t in a..b, g t) + c₃ * (∫ t in a..b, k t)) := by
  have h1 : Continuous fun t ↦ c₁ * f t := continuous_const.mul hf
  have h2 : Continuous fun t ↦ c₂ * g t := continuous_const.mul hg
  have h3 : Continuous fun t ↦ c₃ * k t := continuous_const.mul hk
  have h23 : Continuous fun t ↦ c₂ * g t + c₃ * k t := h2.add h3
  rw [integral_add (h1.intervalIntegrable _ _) (h23.intervalIntegrable _ _),
    integral_add (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _)]
  simp_rw [integral_const_mul]

private lemma sum_ijk_to_kij {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) : (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_swap_2x2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  (sum_ijk_to_kij fun a b c ↦ ∑ d, F a b c d).trans
    (Finset.sum_congr rfl fun _ _ ↦ sum_ijk_to_kij fun a b d ↦ F a b _ d)

private lemma sum_prod_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) (M : Matrix ι ι ℝ) :
    (∑ pq : ι × ι, (u pq.1 * u pq.2) * M pq.1 pq.2) = u ⬝ᵥ (M *ᵥ u) := by
  rw [Fintype.sum_prod_type]; simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_prod_mul_int2 {ι : Type*} [Fintype ι] (a b c d : ℝ) (v : ι → ℝ)
    (G : ι → ι → ℝ → ℝ → ℝ) :
    (∑ p, ∑ q, v p * ((∫ x in a..b, ∫ y in c..d, G p q x y) * v q)) =
      ∑ pq : ι × ι, ∫ x in a..b, ∫ y in c..d, (v pq.1 * v pq.2) * G pq.1 pq.2 x y := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show ∀ I : ℝ, v p * (I * v q) = (v p * v q) * I from fun _ ↦ by ring, ← integral_const_mul]
  congr 1; ext x; rw [← integral_const_mul]

private lemma continuousOn_intervalIntegral_box {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, F x y) (Icc a b) := by
  let g : (Icc a b) → ℝ → ℝ := fun x y ↦ F x.1 (Set.projIcc c d hcd y).1
  have hg : Continuous (Function.uncurry g) :=
    hF.comp_continuous (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp ((continuous_projIcc (h := hcd)).comp continuous_snd)))
      fun p ↦ ⟨p.1.2, (Set.projIcc c d hcd p.2).2⟩
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
      hg c d).congr fun x ↦ integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hcd] at hy; simp [g, Set.projIcc_of_mem hcd hy])

private lemma hasDerivAt_of_rem {f r : ℝ → ℝ} {x f' : ℝ}
    (hrem : ∀ t, f t - f x - (t - x) * f' = (t - x) * r t)
    (hr : Continuous r) (hrx : r x = 0) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_tendsto]
  have heq : ∀ t, ‖t - x‖⁻¹ * ‖f t - f x - (t - x) • f'‖ = |r t| := fun t ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hrem t, abs_mul]
    by_cases htx : t = x; · simp [htx, hrx]
    have ha : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx); field_simp [ha]
  simp_rw [heq]; exact (hr.abs.continuousAt (x := x)).tendsto.trans (by simp [hrx])

private lemma int_poly2 (A B C h : ℝ) :
    ∫ t in (0 : ℝ)..h, (A + B * t + C * t ^ 2) = A * h + B * (h ^ 2 / 2) + C * (h ^ 3 / 3) := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_of_rem
    (f := fun t : ℝ ↦ A * t + B * (t ^ 2 / 2) + C * (t ^ 3 / 3)) (f' := A + B * x + C * x ^ 2)
    (r := fun t ↦ (t - x) * (B / 2 + C * (t + 2 * x) / 3)) (fun _ ↦ by ring) (by fun_prop)
    (by simp)) ((by fun_prop : Continuous fun t ↦ A + B * t + C * t ^ 2).intervalIntegrable
      _ _)]
  ring

end Helpers

/-! ### 1. Unconstrained Neumann 1D $P_1$ Basis, Mass, and Stiffness -/

section NeumannP1

private lemma sum_rank1_quad {α : Type*} [Fintype α] (f c : α → ℝ) :
    ∑ i : α, ∑ j : α, c i * ((f i * f j) * c j) = (∑ i : α, c i * f i) ^ 2 := by
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℝ) (a : α) :
    ∑ i : α, c i * (if i = a then (1 : ℝ) else 0) = c a := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] <;> simp +contextual

private lemma sum_mul_ite_pair {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℝ) {a b : α}
    (hab : a ≠ b) : ∑ i : α, c i * (if i = a ∨ i = b then (1 : ℝ) else 0) = c a + c b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α))]
  · rw [Finset.sum_pair hab]; simp [hab, hab.symm]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2]

/-- 1D unconstrained Neumann $P_1$ mass matrix on all `m + 1` nodes `Fin (m + 1)`. -/
def p1NeumannMass1D (m : ℕ) (h : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
  ∑ k : Fin m, (h / 6) *
    (((if i = k.castSucc ∨ i = k.succ then (1 : ℝ) else 0) *
      (if j = k.castSucc ∨ j = k.succ then 1 else 0)) +
     (if i = k.castSucc then 1 else 0) * (if j = k.castSucc then 1 else 0) +
     (if i = k.succ then 1 else 0) * (if j = k.succ then 1 else 0))

theorem p1NeumannMass1D_def (m : ℕ) (h : ℝ) : p1NeumannMass1D m h = Matrix.of fun i j ↦
    ∑ k : Fin m, (h / 6) * (((if i = k.castSucc ∨ i = k.succ then (1 : ℝ) else 0) *
      (if j = k.castSucc ∨ j = k.succ then 1 else 0)) +
      (if i = k.castSucc then 1 else 0) * (if j = k.castSucc then 1 else 0) +
      (if i = k.succ then 1 else 0) * (if j = k.succ then 1 else 0)) := by rfl

@[simp, grind =] theorem p1NeumannMass1D_apply (m : ℕ) (h : ℝ) (i j : Fin (m + 1)) :
    p1NeumannMass1D m h i j = ∑ k : Fin m, (h / 6) *
      (((if i = k.castSucc ∨ i = k.succ then (1 : ℝ) else 0) *
        (if j = k.castSucc ∨ j = k.succ then 1 else 0)) +
       (if i = k.castSucc then 1 else 0) * (if j = k.castSucc then 1 else 0) +
       (if i = k.succ then 1 else 0) * (if j = k.succ then 1 else 0)) := by rfl

theorem isSymm_p1NeumannMass1D (m : ℕ) (h : ℝ) : (p1NeumannMass1D m h).IsSymm :=
  IsSymm.ext fun _ _ ↦ by
    simp only [p1NeumannMass1D_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- 1D unconstrained Neumann $P_1$ stiffness matrix on all `m + 1` nodes `Fin (m + 1)`. -/
def p1NeumannStiffness1D (m : ℕ) (h : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin m, h⁻¹ *
    (((if i = k.succ then (1 : ℝ) else 0) - (if i = k.castSucc then 1 else 0)) *
     ((if j = k.succ then 1 else 0) - (if j = k.castSucc then 1 else 0)))

theorem p1NeumannStiffness1D_def (m : ℕ) (h : ℝ) : p1NeumannStiffness1D m h = Matrix.of fun i j ↦
    ∑ k : Fin m, h⁻¹ *
      (((if i = k.succ then (1 : ℝ) else 0) - (if i = k.castSucc then 1 else 0)) *
       ((if j = k.succ then 1 else 0) - (if j = k.castSucc then 1 else 0))) := by rfl

@[simp, grind =] theorem p1NeumannStiffness1D_apply (m : ℕ) (h : ℝ) (i j : Fin (m + 1)) :
    p1NeumannStiffness1D m h i j = ∑ k : Fin m, h⁻¹ *
      (((if i = k.succ then (1 : ℝ) else 0) - (if i = k.castSucc then 1 else 0)) *
       ((if j = k.succ then 1 else 0) - (if j = k.castSucc then 1 else 0))) := by rfl

theorem isSymm_p1NeumannStiffness1D (m : ℕ) (h : ℝ) : (p1NeumannStiffness1D m h).IsSymm :=
  IsSymm.ext fun _ _ ↦ by
    simp only [p1NeumannStiffness1D_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact cell-sum quadratic form identity for `p1NeumannMass1D`. -/
theorem dotProduct_mulVec_p1NeumannMass1D (m : ℕ) (h : ℝ) (c : Fin (m + 1) → ℝ) :
    c ⬝ᵥ (p1NeumannMass1D m h *ᵥ c) =
      (h / 6) * ∑ k : Fin m, ((c k.castSucc + c k.succ) ^ 2 + c k.castSucc ^ 2 + c k.succ ^ 2) := by
  simp only [dotProduct, mulVec, p1NeumannMass1D_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_ijk_to_kij]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let f1 : Fin (m + 1) → ℝ := fun i ↦ if i = k.castSucc ∨ i = k.succ then 1 else 0
  let f2 : Fin (m + 1) → ℝ := fun i ↦ if i = k.castSucc then 1 else 0
  let f3 : Fin (m + 1) → ℝ := fun i ↦ if i = k.succ then 1 else 0
  rw [show (∑ i, ∑ j, c i * (h / 6 * (f1 i * f1 j + f2 i * f2 j + f3 i * f3 j) * c j)) =
      (h / 6) * (∑ i, ∑ j, c i * ((f1 i * f1 j) * c j) +
        ∑ i, ∑ j, c i * ((f2 i * f2 j) * c j) + ∑ i, ∑ j, c i * ((f3 i * f3 j) * c j)) by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [sum_rank1_quad, f1, f2, f3, sum_mul_ite_pair c (Fin.castSucc_lt_succ).ne,
    sum_mul_ite_eq c]

/-- Exact cell-sum quadratic form identity for `p1NeumannStiffness1D`. -/
theorem dotProduct_mulVec_p1NeumannStiffness1D (m : ℕ) (h : ℝ) (c : Fin (m + 1) → ℝ) :
    c ⬝ᵥ (p1NeumannStiffness1D m h *ᵥ c) = h⁻¹ * ∑ k : Fin m, (c k.succ - c k.castSucc) ^ 2 := by
  simp only [dotProduct, mulVec, p1NeumannStiffness1D_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_ijk_to_kij]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : Fin (m + 1) → ℝ :=
    fun i ↦ (if i = k.succ then (1 : ℝ) else 0) - (if i = k.castSucc then 1 else 0)
  rw [show (∑ i, ∑ j, c i * (h⁻¹ * (g i * g j) * c j)) = h⁻¹ * ∑ i, ∑ j, c i * ((g i * g j) * c j)
    by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring, sum_rank1_quad g c]
  simp only [g, mul_sub, Finset.sum_sub_distrib, sum_mul_ite_eq]

/-- Positive semidefiniteness of `p1NeumannMass1D m h` for `0 ≤ h`. -/
theorem posSemidef_p1NeumannMass1D (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (p1NeumannMass1D m h).PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.mpr ⟨isHerm_of_symm (isSymm_p1NeumannMass1D m h), fun c ↦ by
    rw [star_trivial, dotProduct_mulVec_p1NeumannMass1D]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)⟩

/-- Positive definiteness of `p1NeumannMass1D m h` for `m ≥ 1` (`[NeZero m]`) and `0 < h`. -/
theorem posDef_p1NeumannMass1D (m : ℕ) [NeZero m] {h : ℝ} (hh : 0 < h) :
    (p1NeumannMass1D m h).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isHerm_of_symm (isSymm_p1NeumannMass1D m h), fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_p1NeumannMass1D]
  have hnn (k : Fin m) : 0 ≤ (c k.castSucc + c k.succ) ^ 2 + c k.castSucc ^ 2 + c k.succ ^ 2 := by
    positivity
  refine lt_of_le_of_ne (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hnn k))
    fun hz ↦ hc (funext fun i ↦ ?_)
  have h0 (k : Fin m) : c k.castSucc = 0 ∧ c k.succ = 0 := by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
      ((mul_eq_zero.mp hz.symm).resolve_left (by positivity)) k (Finset.mem_univ k)
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c k.succ)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c k.castSucc)])⟩
  by_cases hi : i.1 < m
  · rw [show i = (⟨i.1, hi⟩ : Fin m).castSucc from Fin.ext rfl]; exact (h0 ⟨i.1, hi⟩).1
  · have hm : 0 < m := NeZero.pos m; have him : i.1 = m := by have := i.isLt; omega
    rw [show i = Fin.succ ⟨m - 1, Nat.sub_lt hm one_pos⟩ from Fin.ext (by simp [him]; omega)]
    exact (h0 ⟨m - 1, Nat.sub_lt hm one_pos⟩).2

/-- Positive semidefiniteness of `p1NeumannStiffness1D m h` for `0 ≤ h`. -/
theorem posSemidef_p1NeumannStiffness1D (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (p1NeumannStiffness1D m h).PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.mpr ⟨isHerm_of_symm (isSymm_p1NeumannStiffness1D m h), fun c ↦ by
    rw [star_trivial, dotProduct_mulVec_p1NeumannStiffness1D]
    exact mul_nonneg (inv_nonneg.mpr hh) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩

private lemma int_lin_pair {x₀ h : ℝ} (hh : h ≠ 0) (c₀ c₁ d₀ d₁ : ℝ) :
    ∫ x in x₀..(x₀ + h), (c₀ * ((x₀ + h - x) / h) + c₁ * ((x - x₀) / h)) *
      (d₀ * ((x₀ + h - x) / h) + d₁ * ((x - x₀) / h)) =
      (h / 6) * ((c₀ + c₁) * (d₀ + d₁) + c₀ * d₀ + c₁ * d₁) := by
  have hs := (integral_comp_add_left (fun x ↦ (c₀ * ((x₀ + h - x) / h) + c₁ * ((x - x₀) / h)) *
    (d₀ * ((x₀ + h - x) / h) + d₁ * ((x - x₀) / h))) x₀ (a := 0) (b := h)).symm
  rw [add_zero] at hs
  rw [hs, show (fun t ↦ (c₀ * ((x₀ + h - (x₀ + t)) / h) + c₁ * ((x₀ + t - x₀) / h)) *
      (d₀ * ((x₀ + h - (x₀ + t)) / h) + d₁ * ((x₀ + t - x₀) / h))) = fun t ↦ (c₀ * d₀) +
      ((c₀ * (d₁ - d₀) + (c₁ - c₀) * d₀) / h) * t + (((c₁ - c₀) * (d₁ - d₀)) / h ^ 2) * t ^ 2
    from funext fun _ ↦ by field_simp [hh]; ring, int_poly2]; field_simp [hh]; ring

/-- Exact 1D quadrature assembly of `p1NeumannMass1D m h` from `cellHat1DNeumann` when `h ≠ 0`. -/
theorem sum_integral_cellHat1DNeumann_mul (m : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (i j : Fin (m + 1)) :
    ∑ k : Fin m, ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
      cellHat1DNeumann k i x₀ h x * cellHat1DNeumann k j x₀ h x = p1NeumannMass1D m h i j := by
  rw [p1NeumannMass1D_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  have hior (n : Fin (m + 1)) : (if n = k.castSucc then (1 : ℝ) else 0) +
      (if n = k.succ then 1 else 0) = if n = k.castSucc ∨ n = k.succ then 1 else 0 := by
    by_cases h1 : n = k.castSucc <;> by_cases h2 : n = k.succ <;> simp [h1, h2, hne, hne.symm]
  simp_rw [cellHat1DNeumann_eq_comb, Matrix.gridNode1D_succ]; rw [int_lin_pair hh, hior, hior]

/-- Exact 1D quadrature assembly of `p1NeumannStiffness1D m h` from `cellHatDeriv1DNeumann` when
`h ≠ 0`. -/
theorem sum_integral_cellHatDeriv1DNeumann_mul (m : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (i j : Fin (m + 1)) :
    ∑ k : Fin m, ∫ _x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
      cellHatDeriv1DNeumann k i h * cellHatDeriv1DNeumann k j h = p1NeumannStiffness1D m h i j := by
  rw [p1NeumannStiffness1D_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const, smul_eq_mul, Matrix.gridNode1D_sub_self]
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  have heq (n : Fin (m + 1)) : cellHatDeriv1DNeumann k n h =
      h⁻¹ * ((if n = k.succ then (1 : ℝ) else 0) - (if n = k.castSucc then 1 else 0)) := by
    rw [cellHatDeriv1DNeumann_def]; by_cases h1 : n = k.castSucc; · simp [h1, hne]
    by_cases h2 : n = k.succ; · simp [h2, hne.symm]
    simp [h1, h2, show n.1 ≠ k.1 from (h1 <| Fin.ext ·), show n.1 ≠ k.1 + 1 from (h2 <| Fin.ext ·)]
  rw [heq i, heq j]; field_simp [hh]

end NeumannP1

/-! ### 2. Unconstrained Neumann 2D $Q_1$ Phase-Field Operator and Cell-Integral Identity -/

section NeumannQ1

/-- 2D unconstrained Neumann $Q_1$ mass matrix on all `(m + 1) × (m + 1)` mesh nodes. -/
def q1NeumannMass2D (m : ℕ) (h : ℝ) :
    Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  p1NeumannMass1D m h ⊗ₖ p1NeumannMass1D m h

theorem q1NeumannMass2D_def (m : ℕ) (h : ℝ) :
    q1NeumannMass2D m h = p1NeumannMass1D m h ⊗ₖ p1NeumannMass1D m h := by rfl

@[simp, grind =] theorem q1NeumannMass2D_apply (m : ℕ) (h : ℝ) (p q : Fin (m + 1) × Fin (m + 1)) :
    q1NeumannMass2D m h p q = p1NeumannMass1D m h p.1 q.1 * p1NeumannMass1D m h p.2 q.2 := by rfl

theorem isSymm_q1NeumannMass2D (m : ℕ) (h : ℝ) : (q1NeumannMass2D m h).IsSymm := by
  rw [IsSymm, q1NeumannMass2D_def, ← kroneckerMap_transpose, (isSymm_p1NeumannMass1D m h).eq]

theorem posSemidef_q1NeumannMass2D (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (q1NeumannMass2D m h).PosSemidef :=
  (posSemidef_p1NeumannMass1D m hh).kronecker (posSemidef_p1NeumannMass1D m hh)

theorem posDef_q1NeumannMass2D (m : ℕ) [NeZero m] {h : ℝ} (hh : 0 < h) :
    (q1NeumannMass2D m h).PosDef :=
  (posDef_p1NeumannMass1D m hh).kronecker (posDef_p1NeumannMass1D m hh)

/-- 2D unconstrained Neumann $Q_1$ stiffness matrix on all `(m + 1) × (m + 1)` mesh nodes. -/
def q1NeumannStiffness2D (m : ℕ) (h : ℝ) :
    Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  (p1NeumannStiffness1D m h ⊗ₖ p1NeumannMass1D m h) +
    (p1NeumannMass1D m h ⊗ₖ p1NeumannStiffness1D m h)

theorem q1NeumannStiffness2D_def (m : ℕ) (h : ℝ) : q1NeumannStiffness2D m h =
    (p1NeumannStiffness1D m h ⊗ₖ p1NeumannMass1D m h) +
      (p1NeumannMass1D m h ⊗ₖ p1NeumannStiffness1D m h) := by rfl

@[simp, grind =] theorem q1NeumannStiffness2D_apply (m : ℕ) (h : ℝ)
    (p q : Fin (m + 1) × Fin (m + 1)) :
    q1NeumannStiffness2D m h p q = p1NeumannStiffness1D m h p.1 q.1 * p1NeumannMass1D m h p.2 q.2 +
      p1NeumannMass1D m h p.1 q.1 * p1NeumannStiffness1D m h p.2 q.2 := by rfl

theorem isSymm_q1NeumannStiffness2D (m : ℕ) (h : ℝ) : (q1NeumannStiffness2D m h).IsSymm := by
  rw [IsSymm, q1NeumannStiffness2D_def, transpose_add, ← kroneckerMap_transpose,
    ← kroneckerMap_transpose, (isSymm_p1NeumannStiffness1D m h).eq, (isSymm_p1NeumannMass1D m h).eq]

theorem posSemidef_q1NeumannStiffness2D (m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (q1NeumannStiffness2D m h).PosSemidef :=
  ((posSemidef_p1NeumannStiffness1D m hh).kronecker (posSemidef_p1NeumannMass1D m hh)).add
    ((posSemidef_p1NeumannMass1D m hh).kronecker (posSemidef_p1NeumannStiffness1D m hh))

/-- Discrete unconstrained Neumann Ambrosio--Tortorelli phase-field operator
(`eigenphase.tex`, lines 593--605). -/
def q1NeumannPhaseFieldOperator (m : ℕ) (Gc ε h : ℝ) :
    Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  (Gc / (2 * ε)) • q1NeumannMass2D m h + (2 * Gc * ε) • q1NeumannStiffness2D m h

theorem q1NeumannPhaseFieldOperator_def (m : ℕ) (Gc ε h : ℝ) :
    q1NeumannPhaseFieldOperator m Gc ε h =
      (Gc / (2 * ε)) • q1NeumannMass2D m h + (2 * Gc * ε) • q1NeumannStiffness2D m h := by rfl

@[simp, grind =] theorem q1NeumannPhaseFieldOperator_apply (m : ℕ) (Gc ε h : ℝ)
    (p q : Fin (m + 1) × Fin (m + 1)) : q1NeumannPhaseFieldOperator m Gc ε h p q =
      (Gc / (2 * ε)) * q1NeumannMass2D m h p q +
      (2 * Gc * ε) * q1NeumannStiffness2D m h p q := by rfl

theorem isSymm_q1NeumannPhaseFieldOperator (m : ℕ) (Gc ε h : ℝ) :
    (q1NeumannPhaseFieldOperator m Gc ε h).IsSymm :=
  ((isSymm_q1NeumannMass2D m h).smul (Gc / (2 * ε))).add
    ((isSymm_q1NeumannStiffness2D m h).smul (2 * Gc * ε))

theorem posSemidef_q1NeumannPhaseFieldOperator (m : ℕ) {Gc ε h : ℝ}
    (hGc : 0 ≤ Gc) (hε : 0 < ε) (hh : 0 ≤ h) : (q1NeumannPhaseFieldOperator m Gc ε h).PosSemidef :=
  ((posSemidef_q1NeumannMass2D m hh).smul (by positivity)).add
    ((posSemidef_q1NeumannStiffness2D m hh).smul (by positivity))

/-- **Positive definiteness of the unconstrained Neumann $Q_1$ phase-field operator**. -/
theorem posDef_q1NeumannPhaseFieldOperator (m : ℕ) [NeZero m] {Gc ε h : ℝ}
    (hGc : 0 < Gc) (hε : 0 < ε) (hh : 0 < h) : (q1NeumannPhaseFieldOperator m Gc ε h).PosDef :=
  ((posDef_q1NeumannMass2D m hh).smul (by positivity)).add_posSemidef
    ((posSemidef_q1NeumannStiffness2D m hh.le).smul (by positivity))

/-- Discrete unconstrained Neumann crack surface energy on `Fin (m + 1) × Fin (m + 1)`. -/
def q1NeumannPhaseFieldInelasticEnergy (m : ℕ) (Gc ε h : ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((v - fun _ ↦ 1) ⬝ᵥ (q1NeumannPhaseFieldOperator m Gc ε h *ᵥ (v - fun _ ↦ 1)))

theorem q1NeumannPhaseFieldInelasticEnergy_def (m : ℕ) (Gc ε h : ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    q1NeumannPhaseFieldInelasticEnergy m Gc ε h v = (1 / 2 : ℝ) *
      ((v - fun _ ↦ 1) ⬝ᵥ (q1NeumannPhaseFieldOperator m Gc ε h *ᵥ (v - fun _ ↦ 1))) := by rfl

@[simp] theorem q1NeumannPhaseFieldInelasticEnergy_one (m : ℕ) (Gc ε h : ℝ) :
    q1NeumannPhaseFieldInelasticEnergy m Gc ε h (fun _ ↦ 1) = 0 := by
  rw [q1NeumannPhaseFieldInelasticEnergy_def, sub_self, mulVec_zero, dotProduct_zero, mul_zero]

theorem q1NeumannPhaseFieldInelasticEnergy_nonneg (m : ℕ) {Gc ε h : ℝ}
    (hGc : 0 ≤ Gc) (hε : 0 < ε) (hh : 0 ≤ h) (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    0 ≤ q1NeumannPhaseFieldInelasticEnergy m Gc ε h v := by
  have h0 := (posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_q1NeumannPhaseFieldOperator m hGc hε hh)).2 (v - fun _ ↦ 1)
  rw [q1NeumannPhaseFieldInelasticEnergy_def]; rw [star_trivial] at h0; linarith

private lemma q1Cell_sub {m : ℕ} (f g : Fin (m + 1) → ℝ) (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    (∑ p : Fin (m + 1) × Fin (m + 1), (v p - 1) * (f p.1 * g p.2)) =
      (∑ p, v p * (f p.1 * g p.2)) - (∑ i, f i) * (∑ j, g j) := by
  simp only [sub_mul, Finset.sum_sub_distrib, one_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sep_int_y_sq {m : ℕ} (a b : ℝ) (f g : Fin (m + 1) → ℝ → ℝ)
    (u : Fin (m + 1) × Fin (m + 1) → ℝ) (hg : ∀ j, Continuous (g j)) (x : ℝ) :
    (∫ y in a..b, (∑ p, u p * (f p.1 x * g p.2 y)) ^ 2) =
      ∑ pq : (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1)),
        ((u pq.1 * u pq.2) * (f pq.1.1 x * f pq.2.1 x)) *
          (∫ y in a..b, g pq.1.2 y * g pq.2.2 y) := by
  have hsq (y : ℝ) : (∑ p, u p * (f p.1 x * g p.2 y)) ^ 2 =
      ∑ pq : (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1)),
        ((u pq.1 * u pq.2) * (f pq.1.1 x * f pq.2.1 x)) * (g pq.1.2 y * g pq.2.2 y) := by
    symm; rw [Fintype.sum_prod_type, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hsq]
  rw [int_finset_sum Finset.univ fun pq _ ↦
    (continuous_const.mul ((hg pq.1.2).mul (hg pq.2.2))).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun pq _ ↦ integral_const_mul _ _

private lemma sum_sep_int_xy_sq {m : ℕ} (x₀ h : ℝ)
    (f g : Fin m → Fin (m + 1) → ℝ → ℝ) (u : Fin (m + 1) × Fin (m + 1) → ℝ)
    (hf : ∀ k i, Continuous (f k i)) (hg : ∀ l j, Continuous (g l j))
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA : ∀ i j, ∑ k : Fin m, ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1), f k i x * f k j x = A i j)
    (hB : ∀ i j, ∑ l : Fin m, ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1), g l i y * g l j y = B i j) :
    (∑ k : Fin m, ∑ l : Fin m, ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        (∑ p : Fin (m + 1) × Fin (m + 1), u p * (f k p.1 x * g l p.2 y)) ^ 2) =
      u ⬝ᵥ ((A ⊗ₖ B) *ᵥ u) := by
  have hcell (k l : Fin m) : (∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        (∑ p, u p * (f k p.1 x * g l p.2 y)) ^ 2) =
      ∑ pq : (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1)), (u pq.1 * u pq.2) *
        ((∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1), f k pq.1.1 x * f k pq.2.1 x) *
         (∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1), g l pq.1.2 y * g l pq.2.2 y)) := by
    simp_rw [sep_int_y_sq _ _ (f k) (g l) u (hg l)]
    rw [int_finset_sum Finset.univ fun pq _ ↦ ((continuous_const.mul
      ((hf k pq.1.1).mul (hf k pq.2.1))).mul continuous_const).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_mul_const, integral_const_mul, mul_assoc]
  simp_rw [hcell]; rw [sum_ijk_to_kij]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hA, hB]
  exact sum_prod_dotProduct u (A ⊗ₖ B)

private lemma int_xy_split_at (ax bx ay by' ε : ℝ) (E : ℝ → ℝ → ℝ) (Dx Dy : ℝ → ℝ)
    (hEy : ∀ x, Continuous (E x)) (hEx : Continuous fun x ↦ ∫ y in ay..by', E x y)
    (hDx : Continuous Dx) (hDy : Continuous Dy) :
    (∫ x in ax..bx, ∫ y in ay..by', (E x y / (4 * ε) + ε * (Dx y ^ 2 + Dy x ^ 2))) =
      (1 / (4 * ε)) * (∫ x in ax..bx, ∫ y in ay..by', E x y) +
      ((ε * (∫ _x in ax..bx, ∫ y in ay..by', Dx y ^ 2)) +
       (ε * (∫ x in ax..bx, ∫ _y in ay..by', Dy x ^ 2))) := by
  have hdx2 : Continuous fun y ↦ Dx y ^ 2 := hDx.pow 2
  have hint1 (x : ℝ) : (∫ y in ay..by', (E x y / (4 * ε) + ε * (Dx y ^ 2 + Dy x ^ 2))) =
      (1 / (4 * ε)) * (∫ y in ay..by', E x y) +
        (ε * (∫ y in ay..by', Dx y ^ 2) + ε * (∫ _y in ay..by', Dy x ^ 2)) := by
    rw [show (fun y ↦ E x y / (4 * ε) + ε * (Dx y ^ 2 + Dy x ^ 2)) = fun y ↦
        (1 / (4 * ε)) * E x y + (ε * (Dx y ^ 2) + ε * (Dy x ^ 2)) from funext fun _ ↦ by ring,
      int_lin3 (1 / (4 * ε)) ε ε ay by' (hEy x) hdx2 continuous_const]
  simp_rw [hint1]
  exact int_lin3 (1 / (4 * ε)) ε ε ax bx hEx continuous_const
    (by simp_rw [integral_const, smul_eq_mul]; exact continuous_const.mul (hDy.pow 2))

/-- **Exact 2D $Q_1$ cell-integral representation of `q1NeumannPhaseFieldInelasticEnergy`**. -/
theorem q1NeumannPhaseFieldInelasticEnergy_eq_integral (m : ℕ) (Gc : ℝ) {ε h : ℝ}
    (hε : ε ≠ 0) (hh : h ≠ 0) (x₀ : ℝ) (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    q1NeumannPhaseFieldInelasticEnergy m Gc ε h v =
      Gc * ∑ k : Fin m, ∑ l : Fin m,
        ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
            ((1 - q1NeumannCellEval k l v x₀ h x y) ^ 2 / (4 * ε) +
              ε * ((q1NeumannCellDx k l v x₀ h y) ^ 2 + (q1NeumannCellDy k l v x₀ h x) ^ 2)) := by
  let u : Fin (m + 1) × Fin (m + 1) → ℝ := v - fun _ ↦ 1
  have hc (k : Fin m) (i : Fin (m + 1)) := continuous_cellHat1DNeumann k i x₀ h
  have hu_ev (k l : Fin m) (x y : ℝ) :
      (1 - q1NeumannCellEval k l v x₀ h x y) ^ 2 = (q1NeumannCellEval k l u x₀ h x y) ^ 2 := by
    simp only [q1NeumannCellEval_def, u, Pi.sub_apply]
    rw [q1Cell_sub (fun i ↦ cellHat1DNeumann k i x₀ h x) (fun j ↦ cellHat1DNeumann l j x₀ h y) v,
      sum_cellHat1DNeumann_eq_one _ x₀ hh, sum_cellHat1DNeumann_eq_one _ x₀ hh, mul_one,
      ← neg_sq, neg_sub]
  have hu_dx (k l : Fin m) (y : ℝ) :
      q1NeumannCellDx k l v x₀ h y = q1NeumannCellDx k l u x₀ h y := by
    symm; simp only [q1NeumannCellDx_def, u, Pi.sub_apply]
    rw [q1Cell_sub (fun i ↦ cellHatDeriv1DNeumann k i h) (fun j ↦ cellHat1DNeumann l j x₀ h y) v,
      sum_cellHatDeriv1DNeumann_eq_zero, zero_mul, sub_zero]
  have hu_dy (k l : Fin m) (x : ℝ) :
      q1NeumannCellDy k l v x₀ h x = q1NeumannCellDy k l u x₀ h x := by
    symm; simp only [q1NeumannCellDy_def, u, Pi.sub_apply]
    rw [q1Cell_sub (fun i ↦ cellHat1DNeumann k i x₀ h x) (fun j ↦ cellHatDeriv1DNeumann l j h) v,
      sum_cellHatDeriv1DNeumann_eq_zero, mul_zero, sub_zero]
  have hsplit (k l : Fin m) := int_xy_split_at (nd x₀ h k.1) (nd x₀ h (k.1 + 1))
    (nd x₀ h l.1) (nd x₀ h (l.1 + 1)) ε (fun x y ↦ (q1NeumannCellEval k l u x₀ h x y) ^ 2)
    (q1NeumannCellDx k l u x₀ h) (q1NeumannCellDy k l u x₀ h)
    (fun _ ↦ by
      simp_rw [q1NeumannCellEval_def]
      exact (cont_finset_sum _ fun p _ ↦ continuous_const.mul
        (continuous_const.mul (hc l p.2))).pow 2)
    (by simp_rw [q1NeumannCellEval_def, sep_int_y_sq _ _ (fun i x ↦ cellHat1DNeumann k i x₀ h x)
          (fun j y ↦ cellHat1DNeumann l j x₀ h y) u (hc l)]
        exact cont_finset_sum _ fun (pq : (Fin (m + 1) × Fin (m + 1)) ×
            (Fin (m + 1) × Fin (m + 1))) _ ↦
          (continuous_const.mul ((hc k pq.1.1).mul (hc k pq.2.1))).mul continuous_const)
    (by rw [show q1NeumannCellDx k l u x₀ h = fun y ↦
          ∑ p, u p * (cellHatDeriv1DNeumann k p.1 h * cellHat1DNeumann l p.2 x₀ h y)
        from funext fun _ ↦ q1NeumannCellDx_def _ _ _ _ _ _]
        exact cont_finset_sum _ fun p _ ↦ continuous_const.mul (continuous_const.mul (hc l p.2)))
    (by rw [show q1NeumannCellDy k l u x₀ h = fun x ↦
          ∑ p, u p * (cellHat1DNeumann k p.1 x₀ h x * cellHatDeriv1DNeumann l p.2 h)
        from funext fun _ ↦ q1NeumannCellDy_def _ _ _ _ _ _]
        exact cont_finset_sum _ fun p _ ↦ continuous_const.mul ((hc k p.1).mul continuous_const))
  have hiM := sum_integral_cellHat1DNeumann_mul m x₀ hh
  have hiS := sum_integral_cellHatDeriv1DNeumann_mul m x₀ hh
  have hmass := sum_sep_int_xy_sq x₀ h (fun k i x ↦ cellHat1DNeumann k i x₀ h x)
    (fun l j y ↦ cellHat1DNeumann l j x₀ h y) u hc hc _ _ hiM hiM
  have hdx := sum_sep_int_xy_sq x₀ h (fun k i _ ↦ cellHatDeriv1DNeumann k i h)
    (fun l j y ↦ cellHat1DNeumann l j x₀ h y) u (fun _ _ ↦ continuous_const) hc _ _ hiS hiM
  have hdy := sum_sep_int_xy_sq x₀ h (fun k i x ↦ cellHat1DNeumann k i x₀ h x)
    (fun l j _ ↦ cellHatDeriv1DNeumann l j h) u hc (fun _ _ ↦ continuous_const) _ _ hiM hiS
  simp_rw [hu_ev, hu_dx, hu_dy, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    q1NeumannCellEval_def, q1NeumannCellDx_def, q1NeumannCellDy_def]
  rw [hmass, hdx, hdy, ← mul_add, ← dotProduct_add, ← add_mulVec, ← q1NeumannMass2D_def,
    ← q1NeumannStiffness2D_def, q1NeumannPhaseFieldInelasticEnergy_def,
    q1NeumannPhaseFieldOperator_def, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  dsimp only [u]; field_simp [hε]; ring

end NeumannQ1

/-! ### 3. Coupled Vector Plane-Strain Phase-Field System and Alternating Minimization -/

section CoupledPhaseFieldQ1

private lemma continuous_q1DispCellStrain_entry {m : ℕ} (k l : Fin m)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h : ℝ) (r s : Fin 2) :
    Continuous fun z : ℝ × ℝ ↦ q1DispCellStrain k l u x₀ h z.1 z.2 r s := by
  have hx (i) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann k i x₀ h z.1 :=
    (continuous_cellHat1DNeumann k i x₀ h).comp continuous_fst
  have hy (j) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann l j x₀ h z.2 :=
    (continuous_cellHat1DNeumann l j x₀ h).comp continuous_snd
  simp only [q1DispCellStrain_def, TauCeti.PDE.symmStrainMat_apply, q1DispCellJacobian_def,
    q1NeumannCellDx_def, q1NeumannCellDy_def]
  fin_cases r <;> fin_cases s <;> dsimp <;> fun_prop

private lemma continuous_planeStrainEnergyDensity_q1 {m : ℕ} (k l : Fin m) (E ν : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (x₀ h : ℝ) :
    Continuous fun z : ℝ × ℝ ↦
      planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h z.1 z.2) := by
  simp only [planeStrainEnergyDensity_def, Matrix.frobenius_real_inner_eq_sum_mul,
    Elasticity.hookeStress_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.trace, Fin.sum_univ_two]
  have hc := fun r s ↦ continuous_q1DispCellStrain_entry k l u x₀ h r s
  fun_prop

/-- Regularized conforming $Q_1$ phase-field cell stiffness weight $v_h(x, y)^2 + \eta$ on cell
`(k, l)` (`\ref{kAEV6J}`, `\ref{Y3wM39}`). -/
def phaseFieldCellWeight {m : ℕ} (v : Fin (m + 1) × Fin (m + 1) → ℝ) (x₀ h η : ℝ)
    (k l : Fin m) (x y : ℝ) : ℝ :=
  q1NeumannCellEval k l v x₀ h x y ^ 2 + η

theorem phaseFieldCellWeight_def {m : ℕ} (v : Fin (m + 1) × Fin (m + 1) → ℝ) (x₀ h η : ℝ)
    (k l : Fin m) (x y : ℝ) :
    phaseFieldCellWeight v x₀ h η k l x y = q1NeumannCellEval k l v x₀ h x y ^ 2 + η := by rfl

theorem phaseFieldCellWeight_continuousOn {m : ℕ} (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h η : ℝ) (k l : Fin m) :
    ContinuousOn (fun z : ℝ × ℝ ↦ phaseFieldCellWeight v x₀ h η k l z.1 z.2)
      (Icc (Matrix.gridNode1D x₀ h k.1) (Matrix.gridNode1D x₀ h (k.1 + 1)) ×ˢ
       Icc (Matrix.gridNode1D x₀ h l.1) (Matrix.gridNode1D x₀ h (l.1 + 1))) := by
  have hx (i) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann k i x₀ h z.1 :=
    (continuous_cellHat1DNeumann k i x₀ h).comp continuous_fst
  have hy (j) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann l j x₀ h z.2 :=
    (continuous_cellHat1DNeumann l j x₀ h).comp continuous_snd
  refine Continuous.continuousOn ?_
  simp only [phaseFieldCellWeight_def, q1NeumannCellEval_def]
  fun_prop

theorem phaseFieldCellWeight_nonneg {m : ℕ} (v : Fin (m + 1) × Fin (m + 1) → ℝ) (x₀ h : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (k l : Fin m) (x y : ℝ) :
    0 ≤ phaseFieldCellWeight v x₀ h η k l x y := by
  rw [phaseFieldCellWeight_def]; positivity

theorem phaseFieldCellWeight_pos {m : ℕ} (v : Fin (m + 1) × Fin (m + 1) → ℝ) (x₀ h : ℝ)
    {η : ℝ} (hη : 0 < η) (k l : Fin m) (x y : ℝ) :
    0 < phaseFieldCellWeight v x₀ h η k l x y := by
  rw [phaseFieldCellWeight_def]; positivity

/-- Isostatic pinned 2D vector plane-strain $Q_1$ displacement stiffness matrix weighted by
`phaseFieldCellWeight v x₀ h η` (`\ref{Y3wM39}`). -/
def q1PhaseFieldDispStiffness (m : ℕ) (E ν x₀ h η : ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    Matrix (IsoDispDOF m) (IsoDispDOF m) ℝ :=
  q1PlaneStrainPinnedStiffness2D m E ν x₀ h (phaseFieldCellWeight v x₀ h η)

theorem q1PhaseFieldDispStiffness_def (m : ℕ) (E ν x₀ h η : ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    q1PhaseFieldDispStiffness m E ν x₀ h η v =
      q1PlaneStrainPinnedStiffness2D m E ν x₀ h (phaseFieldCellWeight v x₀ h η) := by rfl

theorem isSymm_q1PhaseFieldDispStiffness (m : ℕ) (E ν x₀ h η : ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    (q1PhaseFieldDispStiffness m E ν x₀ h η v).IsSymm :=
  isSymm_q1PlaneStrainPinnedStiffness2D _ _ _ _ _ _

/-- **Positive definiteness of `q1PhaseFieldDispStiffness`** for `[NeZero m]`, `0 < E`,
`-1 < ν < 1/2`, `0 < h`, `0 < η`, and every unconstrained phase field `v`. -/
theorem posDef_q1PhaseFieldDispStiffness (m : ℕ) [NeZero m] {E ν : ℝ} (hE : 0 < E)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (x₀ : ℝ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    (q1PhaseFieldDispStiffness m E ν x₀ h η v).PosDef :=
  posDef_q1PlaneStrainPinnedStiffness2D hE hν1 hν2 hh
    (phaseFieldCellWeight_continuousOn v x₀ h η)
    fun k l x _ y _ ↦ phaseFieldCellWeight_pos v x₀ h hη k l x y

/-- Elastic-strain-energy-weighted 2D $Q_1$ phase-field mass matrix $M_{\mathrm{el}}(u)$
appearing in the phase-field subproblem (`eigenphase.tex`, line 605). -/
def q1ElasticPhaseFieldMass (m : ℕ) (E ν x₀ h : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  Matrix.of fun p q ↦
    2 * ∑ k : Fin m, ∑ l : Fin m,
      ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
        ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
          planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
            ((cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y) *
             (cellHat1DNeumann k q.1 x₀ h x * cellHat1DNeumann l q.2 x₀ h y))

theorem q1ElasticPhaseFieldMass_def (m : ℕ) (E ν x₀ h : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    q1ElasticPhaseFieldMass m E ν x₀ h u = Matrix.of fun p q ↦
      2 * ∑ k : Fin m, ∑ l : Fin m,
        ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
            planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
              ((cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y) *
               (cellHat1DNeumann k q.1 x₀ h x * cellHat1DNeumann l q.2 x₀ h y)) := by rfl

@[simp, grind =] theorem q1ElasticPhaseFieldMass_apply (m : ℕ) (E ν x₀ h : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (p q : Fin (m + 1) × Fin (m + 1)) :
    q1ElasticPhaseFieldMass m E ν x₀ h u p q =
      2 * ∑ k : Fin m, ∑ l : Fin m,
        ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
            planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
              ((cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y) *
               (cellHat1DNeumann k q.1 x₀ h x * cellHat1DNeumann l q.2 x₀ h y)) := by rfl

theorem isSymm_q1ElasticPhaseFieldMass (m : ℕ) (E ν x₀ h : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (q1ElasticPhaseFieldMass m E ν x₀ h u).IsSymm :=
  IsSymm.ext fun _ _ ↦ by
    simp only [q1ElasticPhaseFieldMass_apply]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    congr 1; ext x; congr 1; ext y; ring

/-- Exact quadratic form identity for `q1ElasticPhaseFieldMass`. -/
theorem dotProduct_mulVec_q1ElasticPhaseFieldMass {m : ℕ} (E ν x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    v ⬝ᵥ (q1ElasticPhaseFieldMass m E ν x₀ h u *ᵥ v) =
      2 * ∑ k : Fin m, ∑ l : Fin m,
        ∫ x in Matrix.gridNode1D x₀ h k.1..Matrix.gridNode1D x₀ h (k.1 + 1),
          ∫ y in Matrix.gridNode1D x₀ h l.1..Matrix.gridNode1D x₀ h (l.1 + 1),
            planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
              q1NeumannCellEval k l v x₀ h x y ^ 2 := by
  simp only [dotProduct, mulVec, q1ElasticPhaseFieldMass_apply]
  let I : Fin m → Fin m → (Fin (m + 1) × Fin (m + 1)) → (Fin (m + 1) × Fin (m + 1)) → ℝ :=
    fun k l p q ↦ ∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
          ((cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y) *
           (cellHat1DNeumann k q.1 x₀ h x * cellHat1DNeumann l q.2 x₀ h y))
  have hrw : (∑ p, v p * ∑ q, (2 * ∑ k : Fin m, ∑ l : Fin m, I k l p q) * v q) =
      2 * ∑ k : Fin m, ∑ l : Fin m, ∑ p, ∑ q, v p * (I k l p q * v q) := by
    calc (∑ p, v p * ∑ q, (2 * ∑ k : Fin m, ∑ l : Fin m, I k l p q) * v q)
        = ∑ p, ∑ q, ∑ k : Fin m, ∑ l : Fin m, 2 * (v p * (I k l p q * v q)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ k : Fin m, ∑ l : Fin m, ∑ p, ∑ q, 2 * (v p * (I k l p q * v q)) := sum_swap_2x2 _
      _ = 2 * ∑ k : Fin m, ∑ l : Fin m, ∑ p, ∑ q, v p * (I k l p q * v q) := by
          simp_rw [← Finset.mul_sum]
  rw [hrw]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hk := Matrix.gridNode1D_mono x₀ hh (Nat.le_succ k.1)
  have hl := Matrix.gridNode1D_mono x₀ hh (Nat.le_succ l.1)
  let G : (Fin (m + 1) × Fin (m + 1)) → (Fin (m + 1) × Fin (m + 1)) → ℝ → ℝ → ℝ :=
    fun p q x y ↦ planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
      ((cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y) *
       (cellHat1DNeumann k q.1 x₀ h x * cellHat1DNeumann l q.2 x₀ h y))
  have hGcont (p q) : ContinuousOn (fun z : ℝ × ℝ ↦ G p q z.1 z.2) (box x₀ h k.1 l.1) := by
    have h1 := continuous_planeStrainEnergyDensity_q1 k l E ν u x₀ h
    have hx (i) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann k i x₀ h z.1 :=
      (continuous_cellHat1DNeumann k i x₀ h).comp continuous_fst
    have hy (j) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann l j x₀ h z.2 :=
      (continuous_cellHat1DNeumann l j x₀ h).comp continuous_snd
    exact Continuous.continuousOn (by dsimp only [G]; fun_prop)
  rw [sum_prod_mul_int2, ← int_finset_sum Finset.univ fun pq _ ↦
    (continuousOn_intervalIntegral_box hl
      (continuousOn_const.mul (hGcont pq.1 pq.2))).intervalIntegrable_of_Icc hk]
  refine integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hk] at hx
  have hKy (pq : (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1))) :
      ContinuousOn (fun y ↦ (v pq.1 * v pq.2) * G pq.1 pq.2 x y) (seg x₀ h l.1) :=
    (continuousOn_const.mul (hGcont pq.1 pq.2)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
  rw [← int_finset_sum Finset.univ fun pq _ ↦ (hKy pq).intervalIntegrable_of_Icc hl]
  refine integral_congr fun y _ ↦ ?_
  rw [Fintype.sum_prod_type, q1NeumannCellEval_def, sq, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [G]; ring

/-- Positive semidefiniteness of `q1ElasticPhaseFieldMass` for `0 < E`, `-1 < ν < 1/2`, `0 ≤ h`. -/
theorem posSemidef_q1ElasticPhaseFieldMass (m : ℕ) {E ν : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (q1ElasticPhaseFieldMass m E ν x₀ h u).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHerm_of_symm (isSymm_q1ElasticPhaseFieldMass m E ν x₀ h u), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_q1ElasticPhaseFieldMass E ν x₀ hh u v]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    integral_nonneg (Matrix.gridNode1D_mono x₀ hh (Nat.le_succ k.1)) fun x _ ↦
      integral_nonneg (Matrix.gridNode1D_mono x₀ hh (Nat.le_succ l.1)) fun y _ ↦
        mul_nonneg (planeStrainEnergyDensity_nonneg_of_isSymm hE hν1 hν2
          (isSymm_q1DispCellStrain k l u x₀ h x y)).1 (sq_nonneg _))

/-- Complete unconstrained Neumann phase-field subproblem operator
$K_{\mathrm{pf}}(G_c, \varepsilon, h) + M_{\mathrm{el}}(u)$ (`eigenphase.tex`, line 605). -/
def q1PhaseFieldSubproblemOperator (m : ℕ) (E ν Gc x₀ h ε : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) ℝ :=
  q1NeumannPhaseFieldOperator m Gc ε h + q1ElasticPhaseFieldMass m E ν x₀ h u

theorem q1PhaseFieldSubproblemOperator_def (m : ℕ) (E ν Gc x₀ h ε : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε u =
      q1NeumannPhaseFieldOperator m Gc ε h + q1ElasticPhaseFieldMass m E ν x₀ h u := by rfl

@[simp, grind =] theorem q1PhaseFieldSubproblemOperator_apply (m : ℕ) (E ν Gc x₀ h ε : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (p q : Fin (m + 1) × Fin (m + 1)) :
    q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε u p q =
      q1NeumannPhaseFieldOperator m Gc ε h p q + q1ElasticPhaseFieldMass m E ν x₀ h u p q := by rfl

theorem isSymm_q1PhaseFieldSubproblemOperator (m : ℕ) (E ν Gc x₀ h ε : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε u).IsSymm :=
  (isSymm_q1NeumannPhaseFieldOperator m Gc ε h).add (isSymm_q1ElasticPhaseFieldMass m E ν x₀ h u)

/-- **Positive definiteness of `q1PhaseFieldSubproblemOperator`** for `[NeZero m]`, `0 < E`,
`-1 < ν < 1/2`, `0 < Gc`, `0 < ε`, and `0 < h`. -/
theorem posDef_q1PhaseFieldSubproblemOperator (m : ℕ) [NeZero m] {E ν Gc : ℝ} (hE : 0 < E)
    (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hGc : 0 < Gc) (x₀ : ℝ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) :
    (q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε u).PosDef :=
  (posDef_q1NeumannPhaseFieldOperator m hGc hε hh).add_posSemidef
    (posSemidef_q1ElasticPhaseFieldMass m hE hν1 hν2 x₀ hh.le u)

/-- Right-hand load vector $K_{\mathrm{pf}} \mathbf{1}$ of the phase-field subproblem. -/
def q1PhaseFieldSubproblemRhs (m : ℕ) (Gc ε h : ℝ) : Fin (m + 1) × Fin (m + 1) → ℝ :=
  q1NeumannPhaseFieldOperator m Gc ε h *ᵥ fun _ ↦ 1

theorem q1PhaseFieldSubproblemRhs_def (m : ℕ) (Gc ε h : ℝ) :
    q1PhaseFieldSubproblemRhs m Gc ε h =
      q1NeumannPhaseFieldOperator m Gc ε h *ᵥ fun _ ↦ 1 := by rfl

/-- Discrete coupled 2D vector plane-strain $Q_1$ phase-field total potential energy
(`\ref{Y3wM39}`): `q1PlaneStrainElasticEnergy` with weight `phaseFieldCellWeight v x₀ h η`,
plus unconstrained Neumann inelastic energy `q1NeumannPhaseFieldInelasticEnergy`, minus exact
Westergaard boundary traction work `q1WestergaardTractionWork`. -/
def discretePhaseFieldPotential (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (v : Fin (m + 1) × Fin (m + 1) → ℝ) : ℝ :=
  q1PlaneStrainElasticEnergy m E ν x₀ h (phaseFieldCellWeight v x₀ h η) u +
    q1NeumannPhaseFieldInelasticEnergy m Gc ε h v -
    q1WestergaardTractionWork m a σ₀ x₀ h u

theorem discretePhaseFieldPotential_def (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ) (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v =
      q1PlaneStrainElasticEnergy m E ν x₀ h (phaseFieldCellWeight v x₀ h η) u +
        q1NeumannPhaseFieldInelasticEnergy m Gc ε h v -
        q1WestergaardTractionWork m a σ₀ x₀ h u := by rfl

/-- Exact reduction of `discretePhaseFieldPotential` in `u_pin : IsoDispDOF m → ℝ` (at fixed `v`)
to `quadraticEnergy` with `q1PhaseFieldDispStiffness`. -/
theorem discretePhaseFieldPotential_isoEmbed_eq_quadraticEnergy (m : ℕ) (E ν Gc : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (σ₀ x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (hx_lo : x₀ < -a)
    (hx_hi : a < x₀ + (m : ℝ) * h) (ε η : ℝ) (u_pin : IsoDispDOF m → ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u_pin) v =
      quadraticEnergy (q1PhaseFieldDispStiffness m E ν x₀ h η v)
        (isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h)) u_pin +
        q1NeumannPhaseFieldInelasticEnergy m Gc ε h v := by
  rw [discretePhaseFieldPotential_def,
    q1PlaneStrainElasticEnergy_eq_dotProduct_mulVec E ν x₀ hh
      (phaseFieldCellWeight_continuousOn v x₀ h η),
    ← dotProduct_mulVec_q1PlaneStrainPinnedStiffness2D,
    q1WestergaardTractionWork_eq_dotProduct σ₀ x₀ h ha hx_lo hx_hi,
    isoEmbed_dotProduct, quadraticEnergy_def, q1PhaseFieldDispStiffness_def]
  ring

private lemma q1PlaneStrainElasticEnergy_phaseField_split (m : ℕ) (E ν x₀ : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (η : ℝ) (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    q1PlaneStrainElasticEnergy m E ν x₀ h (phaseFieldCellWeight v x₀ h η) u =
      (1 / 2 : ℝ) * (v ⬝ᵥ (q1ElasticPhaseFieldMass m E ν x₀ h u *ᵥ v)) +
        q1PlaneStrainElasticEnergy m E ν x₀ h (fun _ _ _ _ ↦ η) u := by
  rw [dotProduct_mulVec_q1ElasticPhaseFieldMass E ν x₀ hh u v, q1PlaneStrainElasticEnergy_def,
    q1PlaneStrainElasticEnergy_def, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hk := Matrix.gridNode1D_mono x₀ hh (Nat.le_succ k.1)
  have hl := Matrix.gridNode1D_mono x₀ hh (Nat.le_succ l.1)
  have hW : Continuous fun z : ℝ × ℝ ↦
      planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h z.1 z.2) :=
    continuous_planeStrainEnergyDensity_q1 k l E ν u x₀ h
  have hv : Continuous fun z : ℝ × ℝ ↦ q1NeumannCellEval k l v x₀ h z.1 z.2 := by
    have hx (i) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann k i x₀ h z.1 :=
      (continuous_cellHat1DNeumann k i x₀ h).comp continuous_fst
    have hy (j) : Continuous fun z : ℝ × ℝ ↦ cellHat1DNeumann l j x₀ h z.2 :=
      (continuous_cellHat1DNeumann l j x₀ h).comp continuous_snd
    simp only [q1NeumannCellEval_def]; fun_prop
  have hcell1 (x : ℝ) : IntervalIntegrable
      (fun y ↦ planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
        q1NeumannCellEval k l v x₀ h x y ^ 2) MeasureTheory.volume
      (nd x₀ h l.1) (nd x₀ h (l.1 + 1)) :=
    ((hW.comp (continuous_const.prodMk continuous_id)).mul
      ((hv.comp (continuous_const.prodMk continuous_id)).pow 2)).intervalIntegrable _ _
  have hcell2 (x : ℝ) : IntervalIntegrable
      (fun y ↦ η * planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y))
      MeasureTheory.volume (nd x₀ h l.1) (nd x₀ h (l.1 + 1)) :=
    (continuous_const.mul (hW.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hadd_x : (∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
      ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        phaseFieldCellWeight v x₀ h η k l x y *
          planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y)) =
      (∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
            q1NeumannCellEval k l v x₀ h x y ^ 2) +
      (∫ x in nd x₀ h k.1..nd x₀ h (k.1 + 1),
        ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          η * planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y)) := by
    have hy_split (x : ℝ) : (∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        phaseFieldCellWeight v x₀ h η k l x y *
          planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y)) =
        (∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
            q1NeumannCellEval k l v x₀ h x y ^ 2) +
        (∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
          η * planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y)) := by
      rw [← integral_add (hcell1 x) (hcell2 x)]
      refine integral_congr fun y _ ↦ ?_
      rw [phaseFieldCellWeight_def]; ring
    simp_rw [hy_split]
    have hx1 : ContinuousOn (fun x ↦ ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y) *
          q1NeumannCellEval k l v x₀ h x y ^ 2) (seg x₀ h k.1) :=
      continuousOn_intervalIntegral_box hl (hW.mul (hv.pow 2)).continuousOn
    have hx2 : ContinuousOn (fun x ↦ ∫ y in nd x₀ h l.1..nd x₀ h (l.1 + 1),
        η * planeStrainEnergyDensity E ν (q1DispCellStrain k l u x₀ h x y)) (seg x₀ h k.1) :=
      continuousOn_intervalIntegral_box hl (continuous_const.mul hW).continuousOn
    exact integral_add (hx1.intervalIntegrable_of_Icc hk) (hx2.intervalIntegrable_of_Icc hk)
  rw [hadd_x]

/-- Exact reduction of `discretePhaseFieldPotential` in `v` (at fixed `u`) to `quadraticEnergy`
with `q1PhaseFieldSubproblemOperator` and `q1PhaseFieldSubproblemRhs`. -/
theorem discretePhaseFieldPotential_v_eq_quadraticEnergy (m : ℕ) (E ν Gc a σ₀ x₀ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (ε η : ℝ) (u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ)
    (v : Fin (m + 1) × Fin (m + 1) → ℝ) :
    discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v =
      quadraticEnergy (q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε u)
        (q1PhaseFieldSubproblemRhs m Gc ε h) v +
        (q1PlaneStrainElasticEnergy m E ν x₀ h (fun _ _ _ _ ↦ η) u +
         q1NeumannPhaseFieldInelasticEnergy m Gc ε h 0 -
         q1WestergaardTractionWork m a σ₀ x₀ h u) := by
  let ones : Fin (m + 1) × Fin (m + 1) → ℝ := fun _ ↦ 1
  let Kpf := q1NeumannPhaseFieldOperator m Gc ε h
  have hsym : ones ⬝ᵥ (Kpf *ᵥ v) = (Kpf *ᵥ ones) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_q1NeumannPhaseFieldOperator m Gc ε h).eq, dotProduct_comm]
  have hquad_pf : q1NeumannPhaseFieldInelasticEnergy m Gc ε h v =
      (1 / 2 : ℝ) * (v ⬝ᵥ (Kpf *ᵥ v)) - (Kpf *ᵥ ones) ⬝ᵥ v +
        q1NeumannPhaseFieldInelasticEnergy m Gc ε h 0 := by
    rw [q1NeumannPhaseFieldInelasticEnergy_def, q1NeumannPhaseFieldInelasticEnergy_def]
    change (1 / 2 : ℝ) * ((v - ones) ⬝ᵥ (Kpf *ᵥ (v - ones))) =
      (1 / 2 : ℝ) * (v ⬝ᵥ (Kpf *ᵥ v)) - (Kpf *ᵥ ones) ⬝ᵥ v +
        (1 / 2 : ℝ) * ((0 - ones) ⬝ᵥ (Kpf *ᵥ (0 - ones)))
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, zero_sub, Matrix.mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg, hsym, dotProduct_comm v (Kpf *ᵥ ones)]
    ring
  rw [discretePhaseFieldPotential_def,
    q1PlaneStrainElasticEnergy_phaseField_split m E ν x₀ hh η u v,
    hquad_pf, quadraticEnergy_def, q1PhaseFieldSubproblemOperator_def,
    q1PhaseFieldSubproblemRhs_def, add_mulVec, dotProduct_add]
  dsimp only [Kpf, ones]
  ring

/-- **Unique linear-system minimization in displacement `u_pin`** (`\ref{Y3wM39}`, line 605):
solving `q1PhaseFieldDispStiffness *ᵥ u_pin = isoRestrict (q1WestergaardTractionVec ...)` uniquely
minimizes `u' ↦ discretePhaseFieldPotential ... (isoEmbed u') v` over `Set.univ`. -/
theorem isMinOn_discretePhaseFieldPotential_u_of_mulVec_eq (m : ℕ) [NeZero m] {E ν : ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (Gc : ℝ) {a : ℝ} (ha : 0 ≤ a) (σ₀ x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (hx_lo : x₀ < -a) (hx_hi : a < x₀ + (m : ℝ) * h) (ε : ℝ) {η : ℝ}
    (hη : 0 < η) {v : Fin (m + 1) × Fin (m + 1) → ℝ} {u_pin : IsoDispDOF m → ℝ}
    (hsol : q1PhaseFieldDispStiffness m E ν x₀ h η v *ᵥ u_pin =
      isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h)) :
    IsMinOn (fun u' : IsoDispDOF m → ℝ ↦
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u') v) Set.univ u_pin ∧
      ∀ v_pin : IsoDispDOF m → ℝ,
        discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed v_pin) v =
          discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u_pin) v ↔
          v_pin = u_pin := by
  have hmin : ∀ v_pin : IsoDispDOF m → ℝ,
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u_pin) v ≤
        discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed v_pin) v ∧
        (discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed v_pin) v =
          discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u_pin) v ↔
          v_pin = u_pin) := by
    intro v_pin
    rw [discretePhaseFieldPotential_isoEmbed_eq_quadraticEnergy m E ν Gc ha σ₀ x₀ hh.le hx_lo hx_hi
        ε η u_pin v,
      discretePhaseFieldPotential_isoEmbed_eq_quadraticEnergy m E ν Gc ha σ₀ x₀ hh.le hx_lo hx_hi
        ε η v_pin v]
    have hq := quadraticEnergy_le_of_mulVec_eq
      (posDef_q1PhaseFieldDispStiffness m hE hν1 hν2 x₀ hh hη v) hsol v_pin
    refine ⟨by linarith [hq.1], ⟨fun h ↦ hq.2.mp (by linarith), fun h ↦ by rw [hq.2.mpr h]⟩⟩
  exact ⟨fun v_pin _ ↦ (hmin v_pin).1, fun v_pin ↦ (hmin v_pin).2⟩

/-- **Unique linear-system minimization in phase field `v`** (`\ref{Y3wM39}`, line 605):
solving `q1PhaseFieldSubproblemOperator *ᵥ v_sol = q1PhaseFieldSubproblemRhs` uniquely minimizes
`v' ↦ discretePhaseFieldPotential ... u v'` over `Set.univ`. -/
theorem isMinOn_discretePhaseFieldPotential_v_of_mulVec_eq (m : ℕ) [NeZero m] {E ν Gc : ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) (hGc : 0 < Gc) (a σ₀ x₀ : ℝ) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (η : ℝ) {u : (Fin (m + 1) × Fin (m + 1)) × Fin 2 → ℝ}
    {v_sol : Fin (m + 1) × Fin (m + 1) → ℝ}
    (hsol : q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε u *ᵥ v_sol =
      q1PhaseFieldSubproblemRhs m Gc ε h) :
    IsMinOn (fun v' : Fin (m + 1) × Fin (m + 1) → ℝ ↦
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v') Set.univ v_sol ∧
      ∀ v' : Fin (m + 1) × Fin (m + 1) → ℝ,
        discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v' =
          discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v_sol ↔ v' = v_sol := by
  have hmin : ∀ v' : Fin (m + 1) × Fin (m + 1) → ℝ,
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v_sol ≤
        discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v' ∧
        (discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v' =
          discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η u v_sol ↔ v' = v_sol) := by
    intro v'
    rw [discretePhaseFieldPotential_v_eq_quadraticEnergy m E ν Gc a σ₀ x₀ hh.le ε η u v_sol,
      discretePhaseFieldPotential_v_eq_quadraticEnergy m E ν Gc a σ₀ x₀ hh.le ε η u v']
    have hq := quadraticEnergy_le_of_mulVec_eq
      (posDef_q1PhaseFieldSubproblemOperator m hE hν1 hν2 hGc x₀ hh hε u) hsol v'
    refine ⟨by linarith [hq.1], ⟨fun h ↦ hq.2.mp (by linarith), fun h ↦ by rw [hq.2.mpr h]⟩⟩
  exact ⟨fun v' _ ↦ (hmin v').1, fun v' ↦ (hmin v').2⟩

/-- Initial phase-field condition (`eigenphase.tex`, line 605): `0` on `crackNodes`, `1` elsewhere.
-/
def crackInitialPhaseField {m : ℕ} (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) :
    Fin (m + 1) × Fin (m + 1) → ℝ := fun p ↦ if p ∈ crackNodes then 0 else 1

theorem crackInitialPhaseField_def {m : ℕ} (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) :
    crackInitialPhaseField crackNodes = fun p ↦ if p ∈ crackNodes then 0 else 1 := by rfl

@[simp, grind =] theorem crackInitialPhaseField_apply {m : ℕ}
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) (p : Fin (m + 1) × Fin (m + 1)) :
    crackInitialPhaseField crackNodes p = if p ∈ crackNodes then 0 else 1 := by rfl

theorem crackInitialPhaseField_mem_Icc {m : ℕ}
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) (p : Fin (m + 1) × Fin (m + 1)) :
    crackInitialPhaseField crackNodes p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [crackInitialPhaseField_apply]; split_ifs <;> norm_num

theorem crackInitialPhaseField_eq_zero_iff {m : ℕ}
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) (p : Fin (m + 1) × Fin (m + 1)) :
    crackInitialPhaseField crackNodes p = 0 ↔ p ∈ crackNodes := by
  rw [crackInitialPhaseField_apply]; split_ifs with h <;> simp [h]

theorem crackInitialPhaseField_eq_one_iff {m : ℕ}
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) (p : Fin (m + 1) × Fin (m + 1)) :
    crackInitialPhaseField crackNodes p = 1 ↔ p ∉ crackNodes := by
  rw [crackInitialPhaseField_apply]; split_ifs with h <;> simp [h]

/-- One alternating-directions linear-system update (`eigenphase.tex`, line 605): solves the pinned
plane-strain elastic problem at `uv.2`, then solves the unconstrained Neumann phase-field linear
system at the updated displacement. -/
def alternatingMinStep (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (uv : (IsoDispDOF m → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ)) :
    (IsoDispDOF m → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) :=
  let uNext : IsoDispDOF m → ℝ :=
    (q1PhaseFieldDispStiffness m E ν x₀ h η uv.2)⁻¹ *ᵥ
      isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h)
  let vNext : Fin (m + 1) × Fin (m + 1) → ℝ :=
    (q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε (isoEmbed uNext))⁻¹ *ᵥ
      q1PhaseFieldSubproblemRhs m Gc ε h
  (uNext, vNext)

theorem alternatingMinStep_def (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (uv : (IsoDispDOF m → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ)) :
    alternatingMinStep m E ν Gc a σ₀ x₀ h ε η uv =
      ((q1PhaseFieldDispStiffness m E ν x₀ h η uv.2)⁻¹ *ᵥ
        isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h),
       (q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε
        (isoEmbed ((q1PhaseFieldDispStiffness m E ν x₀ h η uv.2)⁻¹ *ᵥ
          isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h))))⁻¹ *ᵥ
        q1PhaseFieldSubproblemRhs m Gc ε h) := by rfl

/-- Coupled state sequence `(u_k, v_k)` generated by alternating SPD linear solves initialized at
`(u₀, crackInitialPhaseField crackNodes)`. -/
def alternatingMinPair (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ) (u₀ : IsoDispDOF m → ℝ)
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) :
    ℕ → (IsoDispDOF m → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ)
  | 0 => (u₀, crackInitialPhaseField crackNodes)
  | k + 1 => alternatingMinStep m E ν Gc a σ₀ x₀ h ε η
      (alternatingMinPair m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k)

/-- Pinned displacement iterate sequence `u_k` of alternating minimization. -/
def alternatingMinDispSeq (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ) (u₀ : IsoDispDOF m → ℝ)
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) (k : ℕ) : IsoDispDOF m → ℝ :=
  (alternatingMinPair m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k).1

/-- Phase-field iterate sequence `v_k` of alternating minimization seeded by
`crackInitialPhaseField crackNodes`. -/
def alternatingMinPhaseSeq (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ) (u₀ : IsoDispDOF m → ℝ)
    (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) (k : ℕ) :
    Fin (m + 1) × Fin (m + 1) → ℝ :=
  (alternatingMinPair m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k).2

@[simp] theorem alternatingMinPhaseSeq_zero (m : ℕ) (E ν Gc a σ₀ x₀ h ε η : ℝ)
    (u₀ : IsoDispDOF m → ℝ) (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) :
    alternatingMinPhaseSeq m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes 0 =
      crackInitialPhaseField crackNodes := by rfl

/-- **Strict single-step monotone descent for the explicit SPD linear-solve update**
(`eigenphase.tex`, line 605): each half-step solves a strictly positive definite linear system
and lowers `discretePhaseFieldPotential`. -/
theorem alternatingMinStep_descent (m : ℕ) [NeZero m] {E ν Gc : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) (hGc : 0 < Gc) {a : ℝ} (ha : 0 ≤ a) (σ₀ x₀ : ℝ) {h ε η : ℝ}
    (hh : 0 < h) (hx_lo : x₀ < -a) (hx_hi : a < x₀ + (m : ℝ) * h) (hε : 0 < ε) (hη : 0 < η)
    (u₀ : IsoDispDOF m → ℝ) (v₀ : Fin (m + 1) × Fin (m + 1) → ℝ) :
    let uv₁ := alternatingMinStep m E ν Gc a σ₀ x₀ h ε η (u₀, v₀)
    discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed uv₁.1) uv₁.2 ≤
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed uv₁.1) v₀ ∧
    discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed uv₁.1) v₀ ≤
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u₀) v₀ ∧
    discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed uv₁.1) uv₁.2 ≤
      discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η (isoEmbed u₀) v₀ := by
  intro uv₁
  have hKu := posDef_q1PhaseFieldDispStiffness m hE hν1 hν2 x₀ hh hη v₀
  have hsol_u : q1PhaseFieldDispStiffness m E ν x₀ h η v₀ *ᵥ uv₁.1 =
      isoRestrict (q1WestergaardTractionVec m a σ₀ x₀ h) := by
    dsimp only [uv₁]
    rw [alternatingMinStep_def]
    dsimp only
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKu.isUnit),
      Matrix.one_mulVec]
  have hKv := posDef_q1PhaseFieldSubproblemOperator m hE hν1 hν2 hGc x₀ hh hε (isoEmbed uv₁.1)
  have hsol_v : q1PhaseFieldSubproblemOperator m E ν Gc x₀ h ε (isoEmbed uv₁.1) *ᵥ uv₁.2 =
      q1PhaseFieldSubproblemRhs m Gc ε h := by
    dsimp only [uv₁] at hKv ⊢
    rw [alternatingMinStep_def] at hKv ⊢
    dsimp only at hKv ⊢
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKv.isUnit),
      Matrix.one_mulVec]
  have hmin_u := (isMinOn_discretePhaseFieldPotential_u_of_mulVec_eq m hE hν1 hν2 Gc ha σ₀ x₀ hh
    hx_lo hx_hi ε hη hsol_u).1 (mem_univ u₀)
  have hmin_v := (isMinOn_discretePhaseFieldPotential_v_of_mulVec_eq m hE hν1 hν2 hGc a σ₀ x₀ hh
    hε η hsol_v).1 (mem_univ v₀)
  exact ⟨hmin_v, hmin_u, hmin_v.trans hmin_u⟩

/-- **Monotone potential energy descent along the concrete alternating minimization sequence**
seeded at `(u₀, crackInitialPhaseField crackNodes)` (`eigenphase.tex`, line 605). -/
theorem alternatingMinIter_antitone (m : ℕ) [NeZero m] {E ν Gc : ℝ} (hE : 0 < E) (hν1 : -1 < ν)
    (hν2 : ν < 1 / 2) (hGc : 0 < Gc) {a : ℝ} (ha : 0 ≤ a) (σ₀ x₀ : ℝ) {h ε η : ℝ}
    (hh : 0 < h) (hx_lo : x₀ < -a) (hx_hi : a < x₀ + (m : ℝ) * h) (hε : 0 < ε) (hη : 0 < η)
    (u₀ : IsoDispDOF m → ℝ) (crackNodes : Finset (Fin (m + 1) × Fin (m + 1))) :
    Antitone fun k ↦ discretePhaseFieldPotential m E ν Gc a σ₀ x₀ h ε η
      (isoEmbed (alternatingMinDispSeq m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k))
      (alternatingMinPhaseSeq m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact (alternatingMinStep_descent m hE hν1 hν2 hGc ha σ₀ x₀ hh hx_lo hx_hi hε hη
    (alternatingMinDispSeq m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k)
    (alternatingMinPhaseSeq m E ν Gc a σ₀ x₀ h ε η u₀ crackNodes k)).2.2

/-- Non-vacuity witness on `m = 2` (`[-5/2, 5/2]^2`, `h = 5/2`) at Table 1 material/crack
parameters verifying `PosDef` of `q1NeumannPhaseFieldOperator`, `q1PhaseFieldDispStiffness`, and
`q1PhaseFieldSubproblemOperator`, crack initialization, and monotone descent after one
alternating SPD linear solve. -/
theorem discretePhaseField_neumann_witness :
    let E : ℝ := 1e6
    let ν : ℝ := 0.25
    let Gc : ℝ := 5.936506e-5
    let σ₀ : ℝ := 10
    let a : ℝ := 0.403125 / 2
    let x₀ : ℝ := -5 / 2
    let h : ℝ := 5 / 2
    let ε : ℝ := 1 / 100
    let η : ℝ := 1e-6
    let crack : Finset (Fin 3 × Fin 3) := {(1, 1)}
    let uSeq := alternatingMinDispSeq 2 E ν Gc a σ₀ x₀ h ε η 0 crack
    let vSeq := alternatingMinPhaseSeq 2 E ν Gc a σ₀ x₀ h ε η 0 crack
    (q1NeumannPhaseFieldOperator 2 Gc ε h).PosDef ∧
    (q1PhaseFieldDispStiffness 2 E ν x₀ h η (vSeq 0)).PosDef ∧
    (q1PhaseFieldSubproblemOperator 2 E ν Gc x₀ h ε (isoEmbed (uSeq 1))).PosDef ∧
    crackInitialPhaseField crack (1, 1) = 0 ∧
    crackInitialPhaseField crack (0, 0) = 1 ∧
    vSeq 0 (1, 1) = 0 ∧
    discretePhaseFieldPotential 2 E ν Gc a σ₀ x₀ h ε η (isoEmbed (uSeq 1)) (vSeq 1) ≤
      discretePhaseFieldPotential 2 E ν Gc a σ₀ x₀ h ε η (isoEmbed (uSeq 0)) (vSeq 0) ∧
    q1NeumannPhaseFieldInelasticEnergy 2 Gc ε h (fun _ ↦ 1) = 0 := by
  intro E ν Gc σ₀ a x₀ h ε η crack uSeq vSeq
  have hE : 0 < E := by norm_num [E]
  have hν1 : -1 < ν := by norm_num [ν]
  have hν2 : ν < 1 / 2 := by norm_num [ν]
  have hGc : 0 < Gc := by norm_num [Gc]
  have ha : 0 ≤ a := by norm_num [a]
  have hh : 0 < h := by norm_num [h]
  have hx_lo : x₀ < -a := by norm_num [x₀, a]
  have hx_hi : a < x₀ + (2 : ℝ) * h := by norm_num [x₀, a, h]
  have hε : 0 < ε := by norm_num [ε]
  have hη : 0 < η := by norm_num [η]
  refine ⟨posDef_q1NeumannPhaseFieldOperator 2 hGc hε hh,
    posDef_q1PhaseFieldDispStiffness 2 hE hν1 hν2 x₀ hh hη (vSeq 0),
    posDef_q1PhaseFieldSubproblemOperator 2 hE hν1 hν2 hGc x₀ hh hε (isoEmbed (uSeq 1)),
    by simp [crack], by simp [crack], by simp [vSeq, crack],
    alternatingMinIter_antitone 2 hE hν1 hν2 hGc ha σ₀ x₀ hh hx_lo hx_hi hε hη 0 crack
      (Nat.le_succ 0),
    q1NeumannPhaseFieldInelasticEnergy_one 2 Gc ε h⟩

end CoupledPhaseFieldQ1

end Papers.arxiv_2101_12520
