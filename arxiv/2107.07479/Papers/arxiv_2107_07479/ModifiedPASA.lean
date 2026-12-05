module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.GradientProjection

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Modified Polyhedral Active Set Algorithm (Modified PASA) Convergence for NPASA

Formalization of the constructive active-face local-convergence step and global convergence of the
modified Polyhedral Active Set Algorithm (`alg:pasa-aug-lag`) from Diffenderfer and Hager
(`arXiv:2107.07479v1`), proved under standard Lean axioms:

1. **Constructive active-face LCO**: `NLProblem.activeFaceStepMax`, `NLProblem.activeFinset`,
   `NLProblem.activeFaceStep`, and `NLProblem.activeFaceStep_mem_omega_and_activeSet_subset`,
   proving polyhedral feasibility, active-set preservation, boundary constraint activation when
   `t̄ < 1`, and a dichotomy between strict active-set expansion (at most `m` consecutive times)
   and Armijo objective decrease under `(G2)` alone.
2. **Modified PASA global convergence**: `PASAPhase`, `ModifiedPASATrace` starting from arbitrary
   `u 0 ∈ ℝ^n` with initial projection `u 1 = P_Ω(u 0)`, general nonmonotone Phase 1 GPA (`M ≥ 1`)
   with positive `θ` updates, and abstract Phase 2 LCO steps satisfying `(F1)` and Phase-2
   convergence; level-set invariance and `ModifiedPASATrace.antitone_ngpaRefVal`; global
   convergence `ModifiedPASATrace.modifiedPASA_terminates_or_liminf_errorMult0_eq_zero` directly
   under `(G1)` and `(G2)` (plus `_of_u0_mem` and compact-$C^2$ specializations); finite-step
   tolerance termination; and constructive `ModifiedPASATrace.ofInitial` using `activeFaceStep`.

## Main declarations

- **Active-face LCO**: `NLProblem.activeFaceCandFinset`, `NLProblem.activeFaceStepMax`,
  `NLProblem.add_smul_mem_omega_of_activeNullspace`,
  `NLProblem.exists_new_active_of_activeFaceStepMax_lt_one`, `NLProblem.activeFinset`,
  `NLProblem.pasaLocalError_eq_zero_of_pasaProj_one_eq_self`, `NLProblem.activeFaceStep`,
  `NLProblem.activeFaceStep_spec`, `NLProblem.activeFaceStep_spec_of_hasLipschitzGradG2`,
  `NLProblem.activeFaceStep_mem_omega_and_activeSet_subset`.
- **Modified PASA**: `PASAPhase`, `ModifiedPASATrace`, `ModifiedPASATrace.u_one_mem_omega`,
  `ModifiedPASATrace.mem_levelSetS`, `ModifiedPASATrace.antitone_ngpaRefVal`,
  `ModifiedPASATrace.frequently_errorMult0_lt`,
  `ModifiedPASATrace.frequently_errorMult0_lt_of_u0_mem`,
  `ModifiedPASATrace.modifiedPASA_terminates_or_liminf_errorMult0_eq_zero`,
  `ModifiedPASATrace.modifiedPASA_of_isCompact_contDiff`,
  `ModifiedPASATrace.exists_errorMult0_le_of_pos`, `ModifiedPASATrace.ofInitialWithShrink`,
  `ModifiedPASATrace.ofInitial`.

## Source correspondence

- `\label{alg:pasa-aug-lag}` (Section 3.2, Algorithm 4): `PASAPhase`,
  `NLProblem.activeFaceStepMax`, `NLProblem.activeFaceStep`, `ModifiedPASATrace`,
  `ModifiedPASATrace.ofInitialWithShrink`, `ModifiedPASATrace.ofInitial`.
- `\label{thm:pasa-aug-lag-mod-global-conv}`, `\label{subsec:gs-mod-pasa}` (Section 4.2,
  Theorem 4.5): `NLProblem.activeFaceStep_spec`,
  `NLProblem.activeFaceStep_spec_of_hasLipschitzGradG2`,
  `ModifiedPASATrace.modifiedPASA_terminates_or_liminf_errorMult0_eq_zero`,
  `ModifiedPASATrace.modifiedPASA_of_isCompact_contDiff`,
  `ModifiedPASATrace.exists_errorMult0_le_of_pos`.

## Convention notes

Initial projection `u 1 = P_Ω(u 0)` ensures `u 1 ∈ Ω` so `(G1)`–`(G2)` level sets at `u 1`
are nonempty; see `levelSetS_empty_outside_omega_counterexample`.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Constructive Active-Face Local-Convergence Step -/

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Finite candidate step-length set `{1} ∪ {-r_j(x) / ⟪a_j, d⟫ | r_j(x) < 0 ∧ 0 < ⟪a_j, d⟫}`
bounding feasible motion along `d` on the active face of `x`. -/
def activeFaceCandFinset (P : NLProblem n ℓ m)
    (x d : EuclideanSpace ℝ (Fin n)) : Finset ℝ := by
  classical
  exact insert 1 (Finset.univ.image fun j : Fin m ↦
    if P.r x j < 0 ∧ 0 < ⟪P.row j, d⟫_ℝ then -P.r x j / ⟪P.row j, d⟫_ℝ else 1)

/-- Nonemptiness of `P.activeFaceCandFinset x d` (`1` is always a member). -/
theorem activeFaceCandFinset_nonempty (P : NLProblem n ℓ m)
    (x d : EuclideanSpace ℝ (Fin n)) : (P.activeFaceCandFinset x d).Nonempty := by
  classical
  simp [activeFaceCandFinset]

theorem mem_activeFaceCandFinset_iff (P : NLProblem n ℓ m) (x d : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    t ∈ P.activeFaceCandFinset x d ↔
      t = 1 ∨ ∃ j : Fin m, P.r x j < 0 ∧ 0 < ⟪P.row j, d⟫_ℝ ∧
        t = -P.r x j / ⟪P.row j, d⟫_ℝ := by
  classical
  simp only [activeFaceCandFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact Or.inl rfl
    · split_ifs at hj with h
      · exact Or.inr ⟨j, h.1, h.2, hj.symm⟩
      · exact Or.inl hj.symm
  · rintro (rfl | ⟨j, h1, h2, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, by simp only [h1, h2, and_self, ↓reduceIte]⟩

/-- Maximum feasible step length `t̄ ∈ (0, 1]` keeping `x + t • d ∈ P.omega` along an
active-face direction `d ∈ P.activeNullspace x` from `x ∈ P.omega`. -/
def activeFaceStepMax (P : NLProblem n ℓ m) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (P.activeFaceCandFinset x d).min' (P.activeFaceCandFinset_nonempty x d)

theorem activeFaceStepMax_def (P : NLProblem n ℓ m) (x d : EuclideanSpace ℝ (Fin n)) :
    P.activeFaceStepMax x d =
      (P.activeFaceCandFinset x d).min' (P.activeFaceCandFinset_nonempty x d) := rfl

/-- Unit upper bound `activeFaceStepMax x d ≤ 1`. -/
theorem activeFaceStepMax_le_one (P : NLProblem n ℓ m) (x d : EuclideanSpace ℝ (Fin n)) :
    P.activeFaceStepMax x d ≤ 1 :=
  (Finset.min'_le _ _ ((P.mem_activeFaceCandFinset_iff x d 1).2 (Or.inl rfl)))

/-- Strict positivity `0 < activeFaceStepMax x d`. -/
theorem activeFaceStepMax_pos (P : NLProblem n ℓ m) (x d : EuclideanSpace ℝ (Fin n)) :
    0 < P.activeFaceStepMax x d := by
  rw [activeFaceStepMax_def, Finset.lt_min'_iff]
  intro t ht
  rcases (P.mem_activeFaceCandFinset_iff x d t).1 ht with rfl | ⟨j, h1, h2, rfl⟩
  · exact one_pos
  · exact div_pos (neg_pos.2 h1) h2

/-- Ratio bound `activeFaceStepMax x d ≤ -r_j(x) / ⟪a_j, d⟫` for every inactive constraint `j`
with `r_j(x) < 0` and `0 < ⟪a_j, d⟫`. -/
theorem activeFaceStepMax_le_ratio (P : NLProblem n ℓ m) (x d : EuclideanSpace ℝ (Fin n))
    {j : Fin m} (hr : P.r x j < 0) (hd : 0 < ⟪P.row j, d⟫_ℝ) :
    P.activeFaceStepMax x d ≤ -P.r x j / ⟪P.row j, d⟫_ℝ :=
  Finset.min'_le _ _ ((P.mem_activeFaceCandFinset_iff x d _).2 (Or.inr ⟨j, hr, hd, rfl⟩))

/-- On `[0, activeFaceStepMax x d]`, `x + t • d` stays inside `P.omega` and preserves all currently
active constraints `P.activeSet x`. -/
theorem add_smul_mem_omega_of_activeNullspace (P : NLProblem n ℓ m)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega) (hd : d ∈ P.activeNullspace x) {t : ℝ}
    (ht0 : 0 ≤ t) (ht_max : t ≤ P.activeFaceStepMax x d) :
    x + t • d ∈ P.omega ∧ P.activeSet x ⊆ P.activeSet (x + t • d) := by
  have hlin : ∀ j : Fin m, P.r (x + t • d) j = P.r x j + t * ⟪P.row j, d⟫_ℝ := fun j ↦ by
    rw [P.r_apply_eq_inner, P.r_apply_eq_inner, inner_add_right, real_inner_smul_right]; ring
  refine ⟨P.mem_omega_iff.2 fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hlin j]
    by_cases hj_act : j ∈ P.activeSet x
    · rw [P.mem_activeSet_iff.1 hj_act, P.mem_activeNullspace_iff.1 hd j hj_act, mul_zero, add_zero]
    · have hr_neg : P.r x j < 0 :=
        lt_of_le_of_ne (P.mem_omega_iff.1 hx j) (mt P.mem_activeSet_iff.2 hj_act)
      by_cases hpos : 0 < ⟪P.row j, d⟫_ℝ
      · have hratio := ht_max.trans (P.activeFaceStepMax_le_ratio x d hr_neg hpos)
        have hmul : t * ⟪P.row j, d⟫_ℝ ≤ -P.r x j := by
          have := mul_le_mul_of_nonneg_right hratio hpos.le
          rwa [div_mul_cancel₀ _ hpos.ne'] at this
        linarith
      · have hle0 : ⟪P.row j, d⟫_ℝ ≤ 0 := not_lt.1 hpos
        have hmul : t * ⟪P.row j, d⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hle0
        linarith
  · rw [P.mem_activeSet_iff, hlin j, P.mem_activeSet_iff.1 hj,
      P.mem_activeNullspace_iff.1 hd j hj, mul_zero, add_zero]

/-- If `activeFaceStepMax x d < 1`, taking step `t̄ = activeFaceStepMax x d` activates at least one
new constraint in `P.activeSet (x + t̄ • d) \ P.activeSet x`. -/
theorem exists_new_active_of_activeFaceStepMax_lt_one (P : NLProblem n ℓ m)
    {x d : EuclideanSpace ℝ (Fin n)} (hlt : P.activeFaceStepMax x d < 1) :
    ∃ j : Fin m, j ∉ P.activeSet x ∧ j ∈ P.activeSet (x + P.activeFaceStepMax x d • d) := by
  have hmem := Finset.min'_mem (P.activeFaceCandFinset x d) (P.activeFaceCandFinset_nonempty x d)
  rw [← activeFaceStepMax_def, P.mem_activeFaceCandFinset_iff] at hmem
  rcases hmem with heq | ⟨j, h1, h2, hj_eq⟩
  · linarith
  · refine ⟨j, by rw [P.mem_activeSet_iff]; exact h1.ne, ?_⟩
    rw [P.mem_activeSet_iff, P.r_apply_eq_inner, inner_add_right, real_inner_smul_right,
      hj_eq, div_mul_cancel₀ _ h2.ne', P.r_apply_eq_inner]
    ring

/-- Active inequality index set `{j : Fin m | j ∈ P.activeSet x}` as a `Finset (Fin m)`. -/
def activeFinset (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ P.r x j = 0

@[simp, grind =] theorem mem_activeFinset_iff (P : NLProblem n ℓ m)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    j ∈ P.activeFinset x ↔ j ∈ P.activeSet x := by
  dsimp only [activeFinset]
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ P.mem_activeSet_iff.2 h.2, fun h ↦ ⟨Finset.mem_univ j, P.mem_activeSet_iff.1 h⟩⟩

/-- Cardinality bound `(P.activeFinset x).card ≤ m`. -/
theorem card_activeFinset_le (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    (P.activeFinset x).card ≤ m := by
  dsimp only [activeFinset]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- Strict cardinality increase when `P.activeSet x ⊆ P.activeSet y` with a newly activated
constraint `j ∈ P.activeSet y \ P.activeSet x`. -/
theorem activeFinset_ssubset (P : NLProblem n ℓ m) {x y : EuclideanSpace ℝ (Fin n)}
    (hsub : P.activeSet x ⊆ P.activeSet y) {j : Fin m} (hj_not : j ∉ P.activeSet x)
    (hj_in : j ∈ P.activeSet y) :
    (P.activeFinset x).card < (P.activeFinset y).card := by
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_activeFinset_iff] at hi ⊢
    exact hsub hi
  · exact hj_not ((P.mem_activeFinset_iff x j).1 (hle ((P.mem_activeFinset_iff y j).2 hj_in)))

/-- Constructive Armijo active-face LCO step on `P.omega`:
along `d := activeFaceDir q ν x` (with `t̄ := activeFaceStepMax x d`),
if `t̄ < 1` and `F(x + t̄ • d) ≤ F(x)` then take the full boundary step `t̄` (expanding
`activeSet`); otherwise take Armijo backtracking step `t̄ * η ^ j` inside `[0, t̄]` where
`j = backtrackArmijoExp (fun s ↦ F (x + (t̄ * s) • d)) η δ (t̄ * ⟪∇F(x), d⟫)`. -/
def activeFaceStep (P : NLProblem n ℓ m) (q : ℝ) (ν : EuclideanSpace ℝ (Fin ℓ)) (η δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
    let d := P.activeFaceDir q ν x
    let tBar := P.activeFaceStepMax x d
    if P.pasaLocalError q ν x = 0 then x
    else if tBar < 1 ∧ F (x + tBar • d) ≤ F x then x + tBar • d
    else
      let D := tBar * ⟪∇ F x, d⟫_ℝ
      let j := Optimization.backtrackArmijoExp (fun s ↦ F (x + (tBar * s) • d)) η δ D
      x + (tBar * η ^ j) • d

theorem activeFaceStep_armijo_eq (P : NLProblem n ℓ m) (q : ℝ)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (η δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (he : P.pasaLocalError q ν x ≠ 0)
    (hnot : ¬ (P.activeFaceStepMax x (P.activeFaceDir q ν x) < 1 ∧
      P.augLagrangian q (x + P.activeFaceStepMax x (P.activeFaceDir q ν x) •
        P.activeFaceDir q ν x) ν ≤ P.augLagrangian q x ν)) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
    let d := P.activeFaceDir q ν x
    let tBar := P.activeFaceStepMax x d
    P.activeFaceStep q ν η δ x =
      x + (tBar * η ^ Optimization.backtrackArmijoExp (fun s ↦ F (x + (tBar * s) • d))
        η δ (tBar * ⟪∇ F x, d⟫_ℝ)) • d := by
  classical
  dsimp only [activeFaceStep]
  exact (ite_eq_right fun h ↦ absurd h he).trans (ite_eq_right fun h ↦ absurd h hnot)

/-- Sufficient decrease or strict active-set expansion for `NLProblem.activeFaceStep` on a
Lipschitz-gradient neighborhood `Sbar ⊆ P.omega` containing the feasible segment `[x, x + t̄ d]`. -/
theorem activeFaceStep_spec (P : NLProblem n ℓ m) {u0 x : EuclideanSpace ℝ (Fin n)}
    {ν : EuclideanSpace ℝ (Fin ℓ)} {q κ η δ : ℝ} {Sbar : Set (EuclideanSpace ℝ (Fin n))}
    (hκ : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ P.levelSetS u0 ν q)
    (hseg_Sbar : ∀ t ∈ Icc (0 : ℝ) (P.activeFaceStepMax x (P.activeFaceDir q ν x)),
      x + t • P.activeFaceDir q ν x ∈ Sbar)
    (hdiff : ∀ z ∈ Sbar, DifferentiableAt ℝ P.f z ∧ DifferentiableAt ℝ P.h z)
    (hlip : ∀ z₁ ∈ Sbar, ∀ z₂ ∈ Sbar,
      ‖∇ (fun w ↦ P.augLagrangian q w ν) z₁ - ∇ (fun w ↦ P.augLagrangian q w ν) z₂‖ ≤
        κ * ‖z₁ - z₂‖) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ P.augLagrangian q w ν
    let xNext := P.activeFaceStep q ν η δ x
    xNext ∈ P.levelSetS u0 ν q ∧ F xNext ≤ F x ∧
      (P.pasaLocalError q ν x = 0 ∧ xNext = x ∨
        0 < P.pasaLocalError q ν x ∧
          ((P.activeFinset x).card < (P.activeFinset xNext).card ∨
            F xNext ≤ F x - δ * min 1 (2 * η * (1 - δ) / κ) * (P.pasaLocalError q ν x) ^ 2)) := by
  classical
  intro F xNext
  by_cases he0 : P.pasaLocalError q ν x = 0
  · have hxNext : xNext = x := by simp [xNext, activeFaceStep, he0]
    rw [hxNext]
    exact ⟨hx, le_rfl, Or.inl ⟨he0, rfl⟩⟩
  have he_pos : 0 < P.pasaLocalError q ν x :=
    lt_of_le_of_ne (P.pasaLocalError_nonneg q ν x) (Ne.symm he0)
  let d := P.activeFaceDir q ν x
  let tBar := P.activeFaceStepMax x d
  have hd_null : d ∈ P.activeNullspace x := P.activeFaceDir_mem_activeNullspace q ν x
  have htBar_pos : 0 < tBar := P.activeFaceStepMax_pos x d
  have htBar_le1 : tBar ≤ 1 := P.activeFaceStepMax_le_one x d
  have hd_norm : ‖d‖ = P.pasaLocalError q ν x := P.norm_activeFaceDir q ν x
  by_cases hhit : tBar < 1 ∧ F (x + tBar • d) ≤ F x
  · have hxNext : xNext = x + tBar • d := by
      dsimp only [xNext, activeFaceStep]
      split_ifs; tauto
    rw [hxNext]
    obtain ⟨hmem_ω, hsub_act⟩ :=
      P.add_smul_mem_omega_of_activeNullspace hx.1 hd_null htBar_pos.le le_rfl
    obtain ⟨j, hj_not, hj_in⟩ :=
      P.exists_new_active_of_activeFaceStepMax_lt_one hhit.1
    refine ⟨⟨hmem_ω, hhit.2.trans hx.2⟩, hhit.2, Or.inr ⟨he_pos, Or.inl ?_⟩⟩
    exact P.activeFinset_ssubset hsub_act hj_not hj_in
  · have hxNext : xNext =
        x + (tBar * η ^ Optimization.backtrackArmijoExp
          (fun s ↦ F (x + (tBar * s) • d)) η δ (tBar * ⟪∇ F x, d⟫_ℝ)) • d := by
      dsimp only [xNext, activeFaceStep]
      split_ifs; tauto
    have hD_dir : ⟪∇ F x, d⟫_ℝ = -(P.pasaLocalError q ν x) ^ 2 :=
      P.inner_grad_activeFaceDir q ν x
    let D := tBar * ⟪∇ F x, d⟫_ℝ
    have hD_eq : D = -(tBar * (P.pasaLocalError q ν x) ^ 2) := by dsimp [D]; rw [hD_dir]; ring
    have hD_neg : D < 0 := by rw [hD_eq]; exact neg_lt_zero.2 (by positivity)
    have hquad_t : ∀ t ∈ Icc (0 : ℝ) tBar,
        F (x + t • d) ≤ F x + t * ⟪∇ F x, d⟫_ℝ + (κ / 2) * t ^ 2 * ‖d‖ ^ 2 := fun t ht ↦
      Optimization.descent_lemma_of_gradient_lipschitzOn_segment ht.1
        (fun r hr ↦ hseg_Sbar r ⟨hr.1, hr.2.trans ht.2⟩)
        (fun z hz ↦ (P.hasGradientAt_augLagrangian q ν
          (hdiff z hz).1 (hdiff z hz).2).differentiableAt)
        hlip
    let φ : ℝ → ℝ := fun s ↦ F (x + (tBar * s) • d)
    have hφ0 : φ 0 = F x := by simp [φ]
    have hquad_s : ∀ s ∈ Icc (0 : ℝ) 1,
        φ s ≤ φ 0 + s * D + (κ / 2) * (tBar * s) ^ 2 * (P.pasaLocalError q ν x) ^ 2 :=
      fun s hs ↦ by
        have hts : tBar * s ∈ Icc (0 : ℝ) tBar :=
          ⟨mul_nonneg htBar_pos.le hs.1, mul_le_of_le_one_right htBar_pos.le hs.2⟩
        have hq := hquad_t (tBar * s) hts
        rw [hd_norm] at hq
        dsimp only [φ, D]
        simp only [mul_zero, zero_smul, add_zero]
        linarith
    let c : ℝ := 2 * (1 - δ) / (κ * tBar)
    have hc_pos : 0 < c := div_pos (mul_pos two_pos (sub_pos.2 hδ1)) (mul_pos hκ htBar_pos)
    have harm_on : ∀ s ∈ Ioc (0 : ℝ) (min 1 c), φ s ≤ φ 0 + δ * s * D := fun s hs ↦ by
      have hs1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
      have hs_div : s ≤ 2 * (1 - δ) / (κ * tBar) := hs.2.trans (min_le_right _ _)
      have hκts : κ * tBar * s ≤ 2 * (1 - δ) := by
        have hmul := mul_le_mul_of_nonneg_left hs_div (mul_pos hκ htBar_pos).le
        have hrew : (κ * tBar) * (2 * (1 - δ) / (κ * tBar)) = 2 * (1 - δ) := by
          field_simp [hκ.ne', htBar_pos.ne']
        linarith
      have hq := hquad_s s ⟨hs.1.le, hs1⟩
      have hhalf : (κ / 2) * (tBar * s) ^ 2 * (P.pasaLocalError q ν x) ^ 2 ≤
          (1 - δ) * s * (-D) := by
        have hmul := mul_le_mul_of_nonneg_right hκts
          (mul_nonneg (mul_nonneg htBar_pos.le hs.1.le) (sq_nonneg (P.pasaLocalError q ν x)))
        rw [hD_eq]
        nlinarith
      linarith
    obtain ⟨hex, hs_lb⟩ :=
      min_one_mul_le_pow_backtrackArmijoExp_of_min_one hη0 hη1 hc_pos harm_on
    let j := Optimization.backtrackArmijoExp φ η δ D
    let s := η ^ j
    have hs_arm : φ s ≤ φ 0 + δ * s * D := Optimization.backtrackArmijoExp_spec hex
    have hs_nonneg : 0 ≤ s := pow_nonneg hη0.le _
    have hs_le1 : s ≤ 1 := pow_le_one₀ hη0.le hη1.le
    have hts_mem : tBar * s ∈ Icc (0 : ℝ) tBar :=
      ⟨mul_nonneg htBar_pos.le hs_nonneg, mul_le_of_le_one_right htBar_pos.le hs_le1⟩
    have hxNext_eq : xNext = x + (tBar * s) • d := hxNext
    have hxNext_mem : xNext ∈ P.omega := by
      rw [hxNext_eq]
      exact (P.add_smul_mem_omega_of_activeNullspace hx.1 hd_null hts_mem.1 hts_mem.2).1
    have hdec_nonpos : δ * s * D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0.le hs_nonneg) hD_neg.le
    have hFxNext : F xNext = φ s := by rw [hxNext_eq]
    have hxNext_le : F xNext ≤ F x := by linarith
    have hxNext_S : xNext ∈ P.levelSetS u0 ν q := ⟨hxNext_mem, hxNext_le.trans hx.2⟩
    refine ⟨hxNext_S, hxNext_le, Or.inr ⟨he_pos, Or.inr ?_⟩⟩
    have hts_lb : min 1 (2 * η * (1 - δ) / κ) ≤ tBar * s := by
      by_cases htBar_eq1 : tBar = 1
      · have hs_eq : tBar * s = s := by rw [htBar_eq1, one_mul]
        have hc_eq : η * c = 2 * η * (1 - δ) / κ := by
          dsimp only [c]; rw [htBar_eq1, mul_one]; ring
        rw [hs_eq, ← hc_eq]
        exact hs_lb
      · have htBar_lt1 : tBar < 1 := lt_of_le_of_ne htBar_le1 htBar_eq1
        have hF_gt : F x < F (x + tBar • d) := by
          by_contra hle; push Not at hle
          exact hhit ⟨htBar_lt1, hle⟩
        have hq_tBar := hquad_t tBar ⟨htBar_pos.le, le_rfl⟩
        rw [hd_norm, hD_dir] at hq_tBar
        have hpos_diff : 0 < tBar * (P.pasaLocalError q ν x) ^ 2 * (κ / 2 * tBar - 1) := by
          linarith
        have htBar_gt_2κ : 2 / κ < tBar := by
          have hfac : 0 < κ / 2 * tBar - 1 := pos_of_mul_pos_right hpos_diff (by positivity)
          rw [div_lt_iff₀ hκ]
          linarith
        have h2κ_le_tBar : 2 * η * (1 - δ) / κ ≤ tBar := by
          have hprod_le1 : η * (1 - δ) ≤ 1 := by nlinarith
          have h1 : 2 * η * (1 - δ) / κ ≤ 2 / κ := by
            rw [div_le_div_iff_of_pos_right hκ]
            nlinarith
          linarith
        have hprod_lb : tBar * min 1 (η * c) ≤ tBar * s :=
          mul_le_mul_of_nonneg_left hs_lb htBar_pos.le
        have hprod_eq : tBar * min 1 (η * c) = 2 * η * (1 - δ) / κ := by
          rw [mul_min_of_nonneg _ _ htBar_pos.le, mul_one]
          have hrew : tBar * (η * c) = 2 * η * (1 - δ) / κ := by
            dsimp only [c]
            field_simp [hκ.ne', htBar_pos.ne']
          rw [hrew, min_eq_right h2κ_le_tBar]
        exact (min_le_right _ _).trans (hprod_eq ▸ hprod_lb)
    have hD_mul : δ * s * D = -(δ * (tBar * s) * (P.pasaLocalError q ν x) ^ 2) := by
      rw [hD_eq]; ring
    rw [hφ0, hD_mul] at hs_arm
    have hle_mul : δ * min 1 (2 * η * (1 - δ) / κ) * (P.pasaLocalError q ν x) ^ 2 ≤
        δ * (tBar * s) * (P.pasaLocalError q ν x) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts_lb hδ0.le) (sq_nonneg _)
    linarith

/-- At any stationary point `P.pasaProj hne q ν x 1 = x` on `P.omega`, the active-face local error
`P.pasaLocalError q ν x` vanishes. -/
theorem pasaLocalError_eq_zero_of_pasaProj_one_eq_self (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (q : ℝ) (ν : EuclideanSpace ℝ (Fin ℓ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    (hfix : P.pasaProj hne q ν x 1 = x) :
    P.pasaLocalError q ν x = 0 := by
  rw [P.pasaProj_def, eq_comm,
    GameTheory.eq_hilbertProjection_iff hne P.isClosed_omega.isComplete P.convex_omega] at hfix
  obtain ⟨_, hvi⟩ := hfix
  let g : EuclideanSpace ℝ (Fin n) := ∇ (fun z ↦ P.augLagrangian q z ν) x
  have hvi' : ∀ w ∈ P.omega, 0 ≤ ⟪g, w - x⟫_ℝ := fun w hw ↦ by
    have h := hvi w hw
    have hsub : x - (1 : ℝ) • g - x = -g := by rw [one_smul]; abel
    change ⟪x - (1 : ℝ) • g - x, w - x⟫_ℝ ≤ 0 at h
    rw [hsub, inner_neg_left] at h
    linarith
  rw [P.pasaLocalError_eq_zero_iff]
  intro z hz
  have ht₁ : 0 < P.activeFaceStepMax x z := P.activeFaceStepMax_pos x z
  have hw₁ : x + P.activeFaceStepMax x z • z ∈ P.omega :=
    (P.add_smul_mem_omega_of_activeNullspace hx hz ht₁.le le_rfl).1
  have hge : 0 ≤ ⟪g, z⟫_ℝ := by
    have h1 := hvi' _ hw₁
    rw [add_sub_cancel_left, real_inner_smul_right] at h1
    exact nonneg_of_mul_nonneg_right h1 ht₁
  have hz_neg : -z ∈ P.activeNullspace x := (P.activeNullspace x).neg_mem hz
  have ht₂ : 0 < P.activeFaceStepMax x (-z) := P.activeFaceStepMax_pos x (-z)
  have hw₂ : x + P.activeFaceStepMax x (-z) • (-z) ∈ P.omega :=
    (P.add_smul_mem_omega_of_activeNullspace hx hz_neg ht₂.le le_rfl).1
  have hle : ⟪g, z⟫_ℝ ≤ 0 := by
    have h2 := hvi' _ hw₂
    rw [add_sub_cancel_left, real_inner_smul_right, inner_neg_right, mul_neg] at h2
    have hnn : 0 ≤ P.activeFaceStepMax x (-z) * (-⟪g, z⟫_ℝ) := by linarith
    have hneg_nn : 0 ≤ -⟪g, z⟫_ℝ := nonneg_of_mul_nonneg_right hnn ht₂
    linarith
  exact le_antisymm hle hge

/-- Sufficient decrease or strict active-set expansion for `NLProblem.activeFaceStep` directly
under assumption `(G2)` (`HasLipschitzGradG2 u0 ν q dMax κ`) with `0 < dMax`. -/
theorem activeFaceStep_spec_of_hasLipschitzGradG2 (P : NLProblem n ℓ m)
    {u0 x : EuclideanSpace ℝ (Fin n)} {ν : EuclideanSpace ℝ (Fin ℓ)} {q dMax κ η δ : ℝ}
    (hdMax : 0 < dMax) (hG2 : P.HasLipschitzGradG2 u0 ν q dMax κ)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ P.levelSetS u0 ν q) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ P.augLagrangian q w ν
    let xNext := P.activeFaceStep q ν η δ x
    xNext ∈ P.levelSetS u0 ν q ∧ F xNext ≤ F x ∧
      (P.pasaLocalError q ν x = 0 ∧ xNext = x ∨
        0 < P.pasaLocalError q ν x ∧
          ((P.activeFinset x).card < (P.activeFinset xNext).card ∨
            F xNext ≤ F x -
              δ * min (min 1 (2 * η * (1 - δ) / κ) * (P.pasaLocalError q ν x) ^ 2)
                (η * dMax * P.pasaLocalError q ν x))) := by
  classical
  intro F xNext
  obtain ⟨hκ, hG2_diff, hG2_lip⟩ := (P.hasLipschitzGradG2_iff _ _ _ _ _).1 hG2
  let d := P.activeFaceDir q ν x
  let tBar := P.activeFaceStepMax x d
  let e := P.pasaLocalError q ν x
  have hd_null : d ∈ P.activeNullspace x := P.activeFaceDir_mem_activeNullspace q ν x
  have htBar_pos : 0 < tBar := P.activeFaceStepMax_pos x d
  have hd_norm : ‖d‖ = e := P.norm_activeFaceDir q ν x
  by_cases hseg_le : tBar * e ≤ dMax
  · have hseg_enl : ∀ t ∈ Icc (0 : ℝ) tBar,
        x + t • d ∈ P.enlargedLevelSetS u0 ν q dMax := fun t ht ↦ by
      refine ⟨(P.add_smul_mem_omega_of_activeNullspace hx.1 hd_null ht.1 ht.2).1, x, hx, ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hd_norm]
      exact (mul_le_mul_of_nonneg_right ht.2 (P.pasaLocalError_nonneg q ν x)).trans hseg_le
    obtain ⟨hmem, hle, hcases⟩ :=
      P.activeFaceStep_spec hκ hη0 hη1 hδ0 hδ1 hx hseg_enl hG2_diff hG2_lip
    refine ⟨hmem, hle, ?_⟩
    rcases hcases with h0 | ⟨he_pos, hcard | hdec⟩
    · exact Or.inl h0
    · exact Or.inr ⟨he_pos, Or.inl hcard⟩
    · refine Or.inr ⟨he_pos, Or.inr ?_⟩
      have hmin_le : min (min 1 (2 * η * (1 - δ) / κ) * e ^ 2) (η * dMax * e) ≤
          min 1 (2 * η * (1 - δ) / κ) * e ^ 2 := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_left hmin_le hδ0.le
      dsimp only [F, e] at hdec hmul ⊢
      linarith
  · push Not at hseg_le
    have he_pos : 0 < e := pos_of_mul_pos_right (hdMax.trans hseg_le) htBar_pos.le
    have he_ne : e ≠ 0 := he_pos.ne'
    by_cases hhit : tBar < 1 ∧ F (x + tBar • d) ≤ F x
    · have hxNext : xNext = x + tBar • d := by
        dsimp only [xNext, activeFaceStep]
        split_ifs
        all_goals first | rfl | tauto
      rw [hxNext]
      obtain ⟨hmem_ω, hsub_act⟩ :=
        P.add_smul_mem_omega_of_activeNullspace hx.1 hd_null htBar_pos.le le_rfl
      obtain ⟨j, hj_not, hj_in⟩ :=
        P.exists_new_active_of_activeFaceStepMax_lt_one hhit.1
      exact ⟨⟨hmem_ω, hhit.2.trans hx.2⟩, hhit.2,
        Or.inr ⟨he_pos, Or.inl (P.activeFinset_ssubset hsub_act hj_not hj_in)⟩⟩
    · have hxNext : xNext =
          x + (tBar * η ^ Optimization.backtrackArmijoExp
            (fun s ↦ F (x + (tBar * s) • d)) η δ (tBar * ⟪∇ F x, d⟫_ℝ)) • d := by
        dsimp only [xNext, activeFaceStep]
        split_ifs
        all_goals first | rfl | tauto
      have hD_dir : ⟪∇ F x, d⟫_ℝ = -e ^ 2 := P.inner_grad_activeFaceDir q ν x
      let D := tBar * ⟪∇ F x, d⟫_ℝ
      have hD_eq : D = -(tBar * e ^ 2) := by dsimp [D]; rw [hD_dir]; ring
      have hD_neg : D < 0 := by rw [hD_eq]; exact neg_lt_zero.2 (by positivity)
      let φ : ℝ → ℝ := fun s ↦ F (x + (tBar * s) • d)
      have hφ0 : φ 0 = F x := by simp [φ]
      let c₁ : ℝ := dMax / (tBar * e)
      let c₂ : ℝ := 2 * (1 - δ) / (κ * tBar)
      let c : ℝ := min c₁ c₂
      have hc₁_pos : 0 < c₁ := div_pos hdMax (mul_pos htBar_pos he_pos)
      have hc₁_lt1 : c₁ < 1 := (div_lt_one (mul_pos htBar_pos he_pos)).2 hseg_le
      have hc₂_pos : 0 < c₂ := div_pos (mul_pos two_pos (sub_pos.2 hδ1)) (mul_pos hκ htBar_pos)
      have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
      have hc_lt1 : c < 1 := (min_le_left _ _).trans_lt hc₁_lt1
      have harm_on : ∀ s ∈ Ioc (0 : ℝ) (min 1 c), φ s ≤ φ 0 + δ * s * D := fun s hs ↦ by
        have hs_c : s ≤ c := hs.2.trans (min_le_right _ _)
        have hs_c₁ : s ≤ c₁ := hs_c.trans (min_le_left _ _)
        have hs_c₂ : s ≤ c₂ := hs_c.trans (min_le_right _ _)
        have hs_lt1 : s < 1 := hs_c.trans_lt hc_lt1
        have hts_nn : 0 ≤ tBar * s := mul_nonneg htBar_pos.le hs.1.le
        have hts_le_tBar : tBar * s ≤ tBar := mul_le_of_le_one_right htBar_pos.le hs_lt1.le
        have hts_e_le : (tBar * s) * e ≤ dMax := by
          have hmul := mul_le_mul_of_nonneg_left hs_c₁ (mul_pos htBar_pos he_pos).le
          have hrew : (tBar * e) * (dMax / (tBar * e)) = dMax := by
            field_simp [htBar_pos.ne', he_ne]
          linarith
        have hseg_s : ∀ r ∈ Icc (0 : ℝ) (tBar * s),
            x + r • d ∈ P.enlargedLevelSetS u0 ν q dMax := fun r hr ↦ by
          refine ⟨(P.add_smul_mem_omega_of_activeNullspace hx.1 hd_null hr.1
            (hr.2.trans hts_le_tBar)).1, x, hx, ?_⟩
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1, hd_norm]
          exact (mul_le_mul_of_nonneg_right hr.2 he_pos.le).trans hts_e_le
        have hquad := Optimization.descent_lemma_of_gradient_lipschitzOn_segment hts_nn hseg_s
          (fun z hz ↦ (P.hasGradientAt_augLagrangian q ν
            (hG2_diff z hz).1 (hG2_diff z hz).2).differentiableAt)
          hG2_lip
        rw [hd_norm] at hquad
        have hκts : κ * tBar * s ≤ 2 * (1 - δ) := by
          have hmul := mul_le_mul_of_nonneg_left hs_c₂ (mul_pos hκ htBar_pos).le
          have hrew : (κ * tBar) * (2 * (1 - δ) / (κ * tBar)) = 2 * (1 - δ) := by
            field_simp [hκ.ne', htBar_pos.ne']
          linarith
        have hhalf : (κ / 2) * (tBar * s) ^ 2 * e ^ 2 ≤ (1 - δ) * s * (-D) := by
          have hmul := mul_le_mul_of_nonneg_right hκts
            (mul_nonneg (mul_nonneg htBar_pos.le hs.1.le) (sq_nonneg e))
          rw [hD_eq]
          nlinarith
        rw [hφ0]
        dsimp only [φ, D, F] at hquad ⊢
        linarith
      obtain ⟨hex, hs_lb⟩ :=
        min_one_mul_le_pow_backtrackArmijoExp_of_min_one hη0 hη1 hc_pos harm_on
      let j := Optimization.backtrackArmijoExp φ η δ D
      let s := η ^ j
      have hs_arm : φ s ≤ φ 0 + δ * s * D := Optimization.backtrackArmijoExp_spec hex
      have hs_nonneg : 0 ≤ s := pow_nonneg hη0.le _
      have hs_le1 : s ≤ 1 := pow_le_one₀ hη0.le hη1.le
      have hts_mem : tBar * s ∈ Icc (0 : ℝ) tBar :=
        ⟨mul_nonneg htBar_pos.le hs_nonneg, mul_le_of_le_one_right htBar_pos.le hs_le1⟩
      have hxNext_mem : xNext ∈ P.omega := by
        rw [hxNext]
        exact (P.add_smul_mem_omega_of_activeNullspace hx.1 hd_null hts_mem.1 hts_mem.2).1
      have hdec_nonpos : δ * s * D ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0.le hs_nonneg) hD_neg.le
      have hFxNext : F xNext = φ s := by rw [hxNext]
      have hxNext_le : F xNext ≤ F x := by linarith
      refine ⟨⟨hxNext_mem, hxNext_le.trans hx.2⟩, hxNext_le, Or.inr ⟨he_pos, Or.inr ?_⟩⟩
      have hηc_lt1 : η * c < 1 := by nlinarith
      have hηc_le_s : η * c ≤ s := by
        rwa [min_eq_right hηc_lt1.le] at hs_lb
      have hprod_lb : tBar * (η * c) * e ^ 2 ≤ (tBar * s) * e ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηc_le_s htBar_pos.le) (sq_nonneg e)
      have hmin_lb : min (min 1 (2 * η * (1 - δ) / κ) * e ^ 2) (η * dMax * e) ≤
          (tBar * s) * e ^ 2 := by
        rcases min_cases c₁ c₂ with ⟨hc_eq, _⟩ | ⟨hc_eq, _⟩
        · have hrew : tBar * (η * c) * e ^ 2 = η * dMax * e := by
            dsimp only [c]; rw [hc_eq]; dsimp only [c₁]
            field_simp [htBar_pos.ne', he_ne]
          exact (min_le_right _ _).trans (hrew ▸ hprod_lb)
        · have hrew : tBar * (η * c) * e ^ 2 = (2 * η * (1 - δ) / κ) * e ^ 2 := by
            dsimp only [c]; rw [hc_eq]; dsimp only [c₂]
            field_simp [hκ.ne', htBar_pos.ne']
          have h1 : min 1 (2 * η * (1 - δ) / κ) * e ^ 2 ≤ (2 * η * (1 - δ) / κ) * e ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg e)
          exact (min_le_left _ _).trans (h1.trans (hrew ▸ hprod_lb))
      have hD_mul : δ * s * D = -(δ * ((tBar * s) * e ^ 2)) := by
        rw [hD_eq]; ring
      rw [hφ0, hD_mul] at hs_arm
      have hle_mul := mul_le_mul_of_nonneg_left hmin_lb hδ0.le
      dsimp only [e] at hs_arm hle_mul ⊢
      linarith

/-- Active-set preservation along `NLProblem.activeFaceStep`: for every `x ∈ P.omega`,
`P.activeSet x ⊆ P.activeSet (P.activeFaceStep q ν η δ x)` and
`P.activeFaceStep q ν η δ x ∈ P.omega`. -/
theorem activeFaceStep_mem_omega_and_activeSet_subset (P : NLProblem n ℓ m)
    {q η δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ν : EuclideanSpace ℝ (Fin ℓ)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega) :
    P.activeFaceStep q ν η δ x ∈ P.omega ∧
      P.activeSet x ⊆ P.activeSet (P.activeFaceStep q ν η δ x) := by
  classical
  dsimp only [activeFaceStep]
  split_ifs with he0 hhit
  · exact ⟨hx, Subset.rfl⟩
  · exact P.add_smul_mem_omega_of_activeNullspace hx (P.activeFaceDir_mem_activeNullspace q ν x)
      (P.activeFaceStepMax_pos x _).le le_rfl
  · let tBar := P.activeFaceStepMax x (P.activeFaceDir q ν x)
    let j := Optimization.backtrackArmijoExp
      (fun s ↦ P.augLagrangian q (x + (tBar * s) • P.activeFaceDir q ν x) ν) η δ
      (tBar * ⟪∇ (fun z ↦ P.augLagrangian q z ν) x, P.activeFaceDir q ν x⟫_ℝ)
    have ht0 : 0 ≤ tBar * η ^ j :=
      mul_nonneg (P.activeFaceStepMax_pos x _).le (pow_nonneg hη0 j)
    have htm : tBar * η ^ j ≤ tBar :=
      mul_le_of_le_one_right (P.activeFaceStepMax_pos x _).le (pow_le_one₀ hη0 hη1)
    exact P.add_smul_mem_omega_of_activeNullspace hx (P.activeFaceDir_mem_activeNullspace q ν x)
      ht0 htm

end NLProblem

/-! ### 2. Modified PASA Trace and Global Convergence -/

/-- Phase mode (`phaseOne` for gradient projection, `phaseTwo` for linearly constrained
optimization) executed at iteration `i ≥ 1` of Modified PASA. -/
inductive PASAPhase
  /-- Phase 1: nonmonotone Armijo gradient-projection step (GPA) on `P.omega`. -/
  | phaseOne
  /-- Phase 2: linearly constrained optimization step (LCO) on `P.omega`. -/
  | phaseTwo
  deriving DecidableEq, Repr

/-- Algorithmic trace of **Modified PASA** for minimizing `L_q(·, ν)` over `P.omega`:
- Starts from an arbitrary `u 0 ∈ ℝ^n`, projecting onto `P.omega` via
  `u 1 = GameTheory.hilbertProjection ... (u 0)` (which equals `u 0` when `u 0 ∈ P.omega`);
- In `phaseOne` (`i ≥ 1`), executes a general nonmonotone (`M ≥ 1`) Armijo gradient-projection
  step (GPA) along `P.pasaProj hne q ν (u i) (α i) - u i` (`α i ∈ [αMin, αMax]`), using the
  reference window `[max 1 (i + 1 - M), i]`, while allowing positive branching-parameter updates
  (such as `θ ← γ * θ` when undecided variables vanish);
- In `phaseTwo` (`i ≥ 1`), keeps `θ (i + 1) = θ i` stationary, maintains the branching guard
  `θ i * E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1)) ≤ e_PASA(u_i)`, and executes an abstract
  linearly constrained optimizer (LCO) satisfying Hager–Zhang property `(F1)` (feasibility and
  monotone decrease `L_q(u_{i+1}, ν) ≤ L_q(u_i, ν)`) and Phase-2 LCO convergence
  (`liminf e_PASA(u_i) = 0` whenever Phase 2 executes from some index `i₁` onward) under `(G1)`
  and `(G2)` at `(u 1, ν, q)`. -/
structure ModifiedPASATrace {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) where
  /-- Primal iterate sequence `u_i ∈ ℝ^n` (`u 0` unconstrained; `u i ∈ P.omega` for `i ≥ 1`). -/
  u : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Spectral gradient-projection step parameters `α_i`. -/
  α : ℕ → ℝ
  /-- Phase selector (`phaseOne` or `phaseTwo`) at iteration `i ≥ 1`. -/
  phase : ℕ → PASAPhase
  /-- Phase-branching proportionality sequence `θ_i > 0` (stationary during `phaseTwo`). -/
  θ : ℕ → ℝ
  /-- Nonmonotone Armijo lookback window length `M ≥ 1` used by Phase 1 GPA. -/
  M : ℕ
  /-- Lower bound on spectral step parameters. -/
  αMin : ℝ
  /-- Upper bound on spectral step parameters. -/
  αMax : ℝ
  /-- Geometric backtracking contraction factor `η ∈ (0, 1)`. -/
  η : ℝ
  /-- Armijo sufficient-decrease parameter `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Positive nonmonotone lookback window `1 ≤ M`. -/
  hM : 1 ≤ M
  /-- Strict positivity `0 < αMin`. -/
  hαMin : 0 < αMin
  /-- Spectral safeguarding `α_i ∈ [αMin, αMax]`. -/
  hα_mem : ∀ i, α i ∈ Icc αMin αMax
  /-- Strict positivity `0 < η`. -/
  hη0 : 0 < η
  /-- Strict contraction `η < 1`. -/
  hη1 : η < 1
  /-- Strict positivity `0 < δ`. -/
  hδ0 : 0 < δ
  /-- Strict upper bound `δ < 1`. -/
  hδ1 : δ < 1
  /-- Strict positivity `0 < θ_i`. -/
  hθ_pos : ∀ i, 0 < θ i
  /-- Stationarity of `θ` across `phaseTwo` steps (`i ≥ 1`). -/
  hθ_two : ∀ i, 1 ≤ i → phase i = .phaseTwo → θ (i + 1) = θ i
  /-- Initial projection `u_1 = P_Ω(u_0)` onto `P.omega`. -/
  hu1 : u 1 = GameTheory.hilbertProjection P.omega hne P.isClosed_omega.isComplete
    P.convex_omega (u 0)
  /-- General nonmonotone (`M ≥ 1`) Armijo gradient-projection update in `phaseOne` (`i ≥ 1`). -/
  hstep_one : ∀ i, 1 ≤ i → phase i = .phaseOne →
    u (i + 1) =
      u i + (η ^ ngpaBacktrackExp P hne ν q (fun k ↦ u (k + 1)) M hM η δ (α i) (i - 1)) •
        (P.pasaProj hne q ν (u i) (α i) - u i)
  /-- Hager–Zhang LCO property `(F1)`: under `(G1)` and `(G2)` at `(u 1, ν, q)`, any `phaseTwo`
  step from `u i ∈ S(u 1, ν, q)` remains in `P.omega` and monotonically decreases `L_q(·, ν)`. -/
  hlco_step : ∀ {Lmin dMax κ : ℝ},
    P.HasBoundG1 hne (u 1) ν q αMin αMax Lmin dMax →
    P.HasLipschitzGradG2 (u 1) ν q dMax κ →
    ∀ i, 1 ≤ i → phase i = .phaseTwo → u i ∈ P.levelSetS (u 1) ν q →
    u (i + 1) ∈ P.omega ∧ P.augLagrangian q (u (i + 1)) ν ≤ P.augLagrangian q (u i) ν
  /-- Hager–Zhang Phase-2 LCO convergence property: under `(G1)` and `(G2)` at `(u 1, ν, q)`, if
  only `phaseTwo` executes from some index `i₁ ≥ 1` onward, `pasaLocalError` visits `[0, τ)`
  infinitely often for every `τ > 0`. -/
  hlco_conv : ∀ {Lmin dMax κ : ℝ},
    P.HasBoundG1 hne (u 1) ν q αMin αMax Lmin dMax →
    P.HasLipschitzGradG2 (u 1) ν q dMax κ →
    (∃ i₁, 1 ≤ i₁ ∧ ∀ i ≥ i₁, phase i = .phaseTwo) →
    ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ i in atTop, P.pasaLocalError q ν (u i) < τ
  /-- Branching guard ensuring `θ_i * E_{m,0} ≤ e_PASA` whenever `phaseTwo` is selected (`i ≥ 1`).
  -/
  hbranch_two : ∀ i, 1 ≤ i → phase i = .phaseTwo →
    θ i * P.errorMult0 (u i) (ν + (2 * q) • P.h (u i)) (P.pasaMultiplier hne q ν (u i) 1) ≤
      P.pasaLocalError q ν (u i)

namespace ModifiedPASATrace

variable {n ℓ m : ℕ} {P : NLProblem n ℓ m} {hne : P.omega.Nonempty}
  {ν : EuclideanSpace ℝ (Fin ℓ)} {q : ℝ}

/-- The projected initial iterate `T.u 1 = P_Ω(T.u 0)` always belongs to `P.omega`. -/
theorem u_one_mem_omega (T : ModifiedPASATrace P hne ν q) : T.u 1 ∈ P.omega := by
  rw [T.hu1]
  exact GameTheory.hilbertProjection_mem P.omega hne P.isClosed_omega.isComplete P.convex_omega _

/-- When `T.u 0 ∈ P.omega`, the initial projection coincides with `T.u 0`: `T.u 1 = T.u 0`. -/
theorem u_one_eq_u_zero (T : ModifiedPASATrace P hne ν q) (hu0 : T.u 0 ∈ P.omega) :
    T.u 1 = T.u 0 := by
  rw [T.hu1]
  exact GameTheory.hilbertProjection_eq_self hne P.isClosed_omega.isComplete
    P.convex_omega hu0

private lemma pasaProj_one_eq_self_of_dMax_eq_zero (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax : ℝ} (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hdMax0 : dMax = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.levelSetS (T.u 1) ν q) :
    P.pasaProj hne q ν x 1 = x := by
  obtain ⟨_, _, hD⟩ := (P.hasBoundG1_iff _ _ _ _ _ _ _ _).1 hG1
  have hmem : P.pasaProj hne q ν x (T.α 0) - x ∈
      P.searchDirSetD hne (T.u 1) ν q T.αMin T.αMax := ⟨x, hx, T.α 0, T.hα_mem 0, rfl⟩
  have hle := hD _ hmem
  rw [hdMax0] at hle
  have hsub0 : P.pasaProj hne q ν x (T.α 0) - x = 0 := norm_le_zero_iff.1 hle
  have hfixα : P.pasaProj hne q ν x (T.α 0) = x := sub_eq_zero.1 hsub0
  exact (P.pasaProj_eq_self_iff_one hne q ν x (T.hαMin.trans_le (T.hα_mem 0).1)).1 hfixα

/-- Under `(G1)` and `(G2)` at `(T.u 1, ν, q)`, the shifted sequence `v k := T.u (k + 1)` remains
in `P.levelSetS (T.u 1) ν q` and satisfies `L_q(v (k + 1), ν) ≤ ngpaRefVal L_q v T.M k T.hM` at
every step `k : ℕ`. -/
theorem mem_levelSetS_and_ref_le (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ) (k : ℕ) :
    T.u (k + 1) ∈ P.levelSetS (T.u 1) ν q ∧
      P.augLagrangian q (T.u (k + 2)) ν ≤
        ngpaRefVal (fun z ↦ P.augLagrangian q z ν) (fun j ↦ T.u (j + 1)) T.M k T.hM := by
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ T.u (j + 1)
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
  have hmem : ∀ j : ℕ, v j ∈ P.levelSetS (T.u 1) ν q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | k'
      · exact P.self_mem_levelSetS T.u_one_mem_omega ν q
      · have hk'_all : ∀ r ≤ k', v r ∈ P.levelSetS (T.u 1) ν q :=
          fun r hr ↦ ih r (Nat.lt_succ_of_le hr)
        have hFref : ngpaRefVal F v T.M k' T.hM ≤ F (T.u 1) :=
          ngpaRefVal_le_of_window fun r hr ↦ (hk'_all r hr).2
        rcases hph : T.phase (k' + 1) with _ | _
        · have hstep := T.hstep_one (k' + 1) (Nat.succ_pos k') hph
          change v (k' + 1) = v k' +
            (T.η ^ ngpaBacktrackExp P hne ν q v T.M T.hM T.η T.δ (T.α (k' + 1)) k') •
              (P.pasaProj hne q ν (v k') (T.α (k' + 1)) - v k') at hstep
          rw [hstep]
          by_cases hfix : P.pasaProj hne q ν (v k') (T.α (k' + 1)) = v k'
          · rw [hfix, sub_self, smul_zero, add_zero]
            exact hk'_all k' le_rfl
          · exact (ngpa_armijo_step_exists hne hG1 hG2 (hk'_all k' le_rfl) hFref
              T.hαMin (T.hα_mem (k' + 1)) T.hη0 T.hη1 T.hδ0 T.hδ1 hfix).2.2.2
        · obtain ⟨hω, hle⟩ :=
            T.hlco_step hG1 hG2 (k' + 1) (Nat.succ_pos k') hph (hk'_all k' le_rfl)
          exact ⟨hω, hle.trans (hk'_all k' le_rfl).2⟩
  refine ⟨hmem k, ?_⟩
  have hFref : ngpaRefVal F v T.M k T.hM ≤ F (T.u 1) :=
    ngpaRefVal_le_of_window fun r _ ↦ (hmem r).2
  rcases hph : T.phase (k + 1) with _ | _
  · have hstep := T.hstep_one (k + 1) (Nat.succ_pos k) hph
    change v (k + 1) = v k +
      (T.η ^ ngpaBacktrackExp P hne ν q v T.M T.hM T.η T.δ (T.α (k + 1)) k) •
        (P.pasaProj hne q ν (v k) (T.α (k + 1)) - v k) at hstep
    change F (v (k + 1)) ≤ ngpaRefVal F v T.M k T.hM
    rw [hstep]
    by_cases hfix : P.pasaProj hne q ν (v k) (T.α (k + 1)) = v k
    · rw [hfix, sub_self, smul_zero, add_zero]
      exact le_ngpaRefVal_self F v T.M k T.hM
    · obtain ⟨hD_neg, _, harm, _⟩ := ngpa_armijo_step_exists hne hG1 hG2 (hmem k) hFref
        T.hαMin (T.hα_mem (k + 1)) T.hη0 T.hη1 T.hδ0 T.hδ1 hfix
      have hdec_np : T.δ *
          T.η ^ ngpaBacktrackExp P hne ν q v T.M T.hM T.η T.δ (T.α (k + 1)) k *
          ⟪∇ F (v k), P.pasaProj hne q ν (v k) (T.α (k + 1)) - v k⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg T.hδ0.le (pow_nonneg T.hη0.le _)) hD_neg.le
      dsimp only [F] at harm hdec_np ⊢
      linarith
  · obtain ⟨_, hle⟩ := T.hlco_step hG1 hG2 (k + 1) (Nat.succ_pos k) hph (hmem k)
    exact hle.trans (le_ngpaRefVal_self F v T.M k T.hM)

/-- Level-set invariance `T.u i ∈ P.levelSetS (T.u 1) ν q` for all `i ≥ 1` under `(G1)` and `(G2)`
at `(T.u 1, ν, q)`. -/
theorem mem_levelSetS (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ) {i : ℕ} (hi : 1 ≤ i) :
    T.u i ∈ P.levelSetS (T.u 1) ν q := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  exact (T.mem_levelSetS_and_ref_le hG1 hG2 k).1

/-- Polyhedral feasibility `T.u i ∈ P.omega` for all `i ≥ 1` under `(G1)` and `(G2)`. -/
theorem mem_omega (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ) {i : ℕ} (hi : 1 ≤ i) :
    T.u i ∈ P.omega :=
  (T.mem_levelSetS hG1 hG2 hi).1

/-- Nonmonotone reference value `R k := ngpaRefVal (L_q(·, ν)) (fun j ↦ T.u (j + 1)) T.M k T.hM` is
antitone across all Modified PASA steps (both Phase 1 GPA and Phase 2 LCO). -/
theorem antitone_ngpaRefVal (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ) :
    Antitone (fun k ↦
      ngpaRefVal (fun z ↦ P.augLagrangian q z ν) (fun j ↦ T.u (j + 1)) T.M k T.hM) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ T.u (j + 1)
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [ngpaRefVal_def]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_range, lt_min_iff] at hj
  rcases j with _ | j'
  · simpa [F, v] using (T.mem_levelSetS_and_ref_le hG1 hG2 k).2
  · have hj' : j' < min (k + 1) T.M := by omega
    rw [show k + 1 - (j' + 1) = k - j' by omega]
    exact Finset.le_sup' (f := fun r ↦ F (v (k - r))) (Finset.mem_range.2 hj')

private lemma phaseOne_step_armijo (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ) {s : ℕ}
    (hphase : T.phase (s + 1) = .phaseOne)
    (hne_proj : P.pasaProj hne q ν (T.u (s + 1)) (T.α (s + 1)) ≠ T.u (s + 1)) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
    let v : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ T.u (j + 1)
    let j := ngpaBacktrackExp P hne ν q v T.M T.hM T.η T.δ (T.α (s + 1)) s
    min 1 (2 * T.η * (1 - T.δ) / (κ * T.αMax)) ≤ T.η ^ j ∧
      F (v (s + 1)) ≤ ngpaRefVal F v T.M s T.hM +
        T.δ * T.η ^ j * ⟪∇ F (v s), P.pasaProj hne q ν (v s) (T.α (s + 1)) - v s⟫_ℝ := by
  intro F v j
  have hsS : v s ∈ P.levelSetS (T.u 1) ν q := (T.mem_levelSetS_and_ref_le hG1 hG2 s).1
  have hFref : ngpaRefVal F v T.M s T.hM ≤ F (T.u 1) :=
    ngpaRefVal_le_of_window fun r _ ↦ (T.mem_levelSetS_and_ref_le hG1 hG2 r).1.2
  obtain ⟨_, hs_lb, harm, _⟩ := ngpa_armijo_step_exists hne hG1 hG2 hsS hFref
    T.hαMin (T.hα_mem (s + 1)) T.hη0 T.hη1 T.hδ0 T.hδ1 hne_proj
  have hstep := T.hstep_one (s + 1) (Nat.succ_pos s) hphase
  change v (s + 1) = v s + T.η ^ j • (P.pasaProj hne q ν (v s) (T.α (s + 1)) - v s) at hstep
  rw [hstep]
  exact ⟨hs_lb, harm⟩

/-- Under `(G1)` and `(G2)` at `(T.u 1, ν, q)`, for every `τ > 0` the Modified PASA multiplier
error estimator `E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1))` falls strictly below `τ` infinitely
often. -/
theorem frequently_errorMult0_lt (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ)
    {τ : ℝ} (hτ_pos : 0 < τ) :
    ∃ᶠ i in atTop,
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) < τ := by
  let em : ℕ → ℝ := fun i ↦
    P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1)
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ T.u (j + 1)
  let R : ℕ → ℝ := fun k ↦ ngpaRefVal F v T.M k T.hM
  obtain ⟨hdMax_nn, hLmin, _⟩ := (P.hasBoundG1_iff _ _ _ _ _ _ _ _).1 hG1
  obtain ⟨hκ_pos, hG2_diff, _⟩ := (P.hasLipschitzGradG2_iff _ _ _ _ _).1 hG2
  have hmemS : ∀ k, v k ∈ P.levelSetS (T.u 1) ν q :=
    fun k ↦ (T.mem_levelSetS_and_ref_le hG1 hG2 k).1
  have hR_anti : Antitone R := T.antitone_ngpaRefVal hG1 hG2
  rcases hdMax_nn.eq_or_lt with hd0 | _
  · refine (Filter.eventually_atTop.2 ⟨1, fun i hi ↦ ?_⟩).frequently
    have hiS := T.mem_levelSetS hG1 hG2 hi
    have hfix := T.pasaProj_one_eq_self_of_dMax_eq_zero hG1 hd0.symm hiS
    have hdiff := hG2_diff (T.u i)
      (P.levelSetS_subset_enlargedLevelSetS (T.u 1) ν q hdMax_nn hiS)
    have hem0 : em i = 0 :=
      (P.errorMult0_pasaMultiplier_one_eq_zero_iff hne q ν hiS.1 hdiff.1 hdiff.2).2 hfix
    change em i < τ
    rw [hem0]
    exact hτ_pos
  by_contra hnot_freq
  rw [Filter.not_frequently] at hnot_freq
  simp only [not_lt] at hnot_freq
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hnot_freq
  have hα_pos : ∀ i, 0 < T.α i := fun i ↦ T.hαMin.trans_le (T.hα_mem i).1
  have hαMax_pos : 0 < T.αMax := (hα_pos 0).trans_le (T.hα_mem 0).2
  let c₁ : ℝ := min 1 (2 * T.η * (1 - T.δ) / (κ * T.αMax))
  have hc₁_pos : 0 < c₁ :=
    lt_min zero_lt_one (div_pos (mul_pos (mul_pos two_pos T.hη0) (sub_pos.2 T.hδ1))
      (mul_pos hκ_pos hαMax_pos))
  let ε₁ : ℝ := T.δ * c₁ * (min 1 T.αMin * τ)
  have hε₁_pos : 0 < ε₁ :=
    mul_pos (mul_pos T.hδ0 hc₁_pos) (mul_pos (lt_min zero_lt_one T.hαMin) hτ_pos)
  have hone_dec : ∀ s, i₀ ≤ s + 1 → T.phase (s + 1) = .phaseOne →
      F (v (s + 1)) ≤ R s - ε₁ := by
    intro s hs hph
    have hem_ge : τ ≤ em (s + 1) := hi₀ (s + 1) hs
    have hsS : v s ∈ P.levelSetS (T.u 1) ν q := hmemS s
    have hdiff_s := hG2_diff (v s)
      (P.levelSetS_subset_enlargedLevelSetS (T.u 1) ν q hdMax_nn hsS)
    have hne_proj : P.pasaProj hne q ν (v s) (T.α (s + 1)) ≠ v s := by
      intro hfix
      rw [P.pasaProj_eq_self_iff_one hne q ν (v s) (hα_pos (s + 1)),
        ← P.errorMult0_pasaMultiplier_one_eq_zero_iff hne q ν hsS.1 hdiff_s.1 hdiff_s.2] at hfix
      change em (s + 1) = 0 at hfix
      linarith
    obtain ⟨hs_lb, harm⟩ := T.phaseOne_step_armijo hG1 hG2 hph hne_proj
    have hdescent := P.min_one_mul_errorMult0_le_neg_inner hne q ν hsS.1 T.hαMin
      (T.hα_mem (s + 1)).1 hdiff_s.1 hdiff_s.2
    have hdesc_neg : ⟪∇ F (v s), P.pasaProj hne q ν (v s) (T.α (s + 1)) - v s⟫_ℝ ≤
        -(min 1 T.αMin * τ) := by
      have h1 : min 1 T.αMin * τ ≤ min 1 T.αMin * em (s + 1) :=
        mul_le_mul_of_nonneg_left hem_ge (le_min zero_le_one T.hαMin.le)
      change min 1 T.αMin * em (s + 1) ≤ _ at hdescent
      linarith
    set j := ngpaBacktrackExp P hne ν q v T.M T.hM T.η T.δ (T.α (s + 1)) s
    have h1 : T.δ * T.η ^ j *
        ⟪∇ F (v s), P.pasaProj hne q ν (v s) (T.α (s + 1)) - v s⟫_ℝ ≤
        T.δ * T.η ^ j * (-(min 1 T.αMin * τ)) :=
      mul_le_mul_of_nonneg_left hdesc_neg (mul_nonneg T.hδ0.le (pow_nonneg T.hη0.le _))
    have h2 : T.δ * c₁ * (min 1 T.αMin * τ) ≤ T.δ * T.η ^ j * (min 1 T.αMin * τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_lb T.hδ0.le)
        (mul_nonneg (le_min zero_lt_one.le T.hαMin.le) hτ_pos.le)
    dsimp only [ε₁]
    linarith
  by_cases hex_one : ∀ N, ∃ i ≥ N, 1 ≤ i ∧ T.phase i = .phaseOne
  · have hone_tail : ∀ s : ℕ, i₀ ≤ s + 1 → T.phase (s + 1) = .phaseOne →
        ∀ t : ℕ, s + 1 ≤ t → F (v t) ≤ R s - ε₁ := by
      intro s hs hph t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction d with
      | zero => exact hone_dec s hs hph
      | succ d ih =>
        rw [← Nat.add_assoc]
        have ih' := ih (Nat.le_add_right _ _)
        rcases hph_d : T.phase (s + 1 + d + 1) with _ | _
        · have hdrop := hone_dec (s + 1 + d) (by omega) hph_d
          have hanti_R : R (s + 1 + d) ≤ R s := hR_anti (by omega)
          linarith
        · obtain ⟨_, hle⟩ := T.hlco_step hG1 hG2 (s + 1 + d + 1) (by omega) hph_d
            (hmemS (s + 1 + d))
          exact hle.trans ih'
    have hR_drop : ∀ s : ℕ, i₀ ≤ s + 1 → T.phase (s + 1) = .phaseOne →
        R (s + T.M) ≤ R s - ε₁ := by
      intro s hs hph
      dsimp only [R]
      rw [ngpaRefVal_def]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [Finset.mem_range, lt_min_iff] at hj
      exact hone_tail s hs hph (s + T.M - j) (by omega)
    let nextS : ℕ → ℕ := fun n ↦ (hex_one (n + 1)).choose - 1
    have hnextS_ge : ∀ n, n ≤ nextS n := fun n ↦ by
      have h := (hex_one (n + 1)).choose_spec.1
      dsimp only [nextS]; omega
    have hnextS_ph : ∀ n, T.phase (nextS n + 1) = .phaseOne := fun n ↦ by
      have h1 := (hex_one (n + 1)).choose_spec.2.1
      have hph := (hex_one (n + 1)).choose_spec.2.2
      rwa [show nextS n + 1 = (hex_one (n + 1)).choose by dsimp only [nextS]; omega]
    let seq : ℕ → ℕ := fun r ↦ Nat.rec (nextS i₀) (fun _ prev ↦ nextS (prev + T.M)) r
    have hseq_zero : seq 0 = nextS i₀ := rfl
    have hseq_succ : ∀ r, seq (r + 1) = nextS (seq r + T.M) := fun _ ↦ rfl
    have hseq_i0 : ∀ r, i₀ ≤ seq r + 1 := fun r ↦ by
      induction r with
      | zero => rw [hseq_zero]; exact (hnextS_ge i₀).trans (Nat.le_succ _)
      | succ r ih => rw [hseq_succ r]; have := hnextS_ge (seq r + T.M); omega
    have hseq_ph : ∀ r, T.phase (seq r + 1) = .phaseOne := fun r ↦ by
      cases r with
      | zero => rw [hseq_zero]; exact hnextS_ph i₀
      | succ r => rw [hseq_succ r]; exact hnextS_ph (seq r + T.M)
    have hiter : ∀ r : ℕ, R (seq r + T.M) ≤ R (seq 0) - ((r + 1 : ℕ) : ℝ) * ε₁ := by
      intro r
      induction r with
      | zero => simpa using hR_drop (seq 0) (hseq_i0 0) (hseq_ph 0)
      | succ r ih =>
        have hdrop := hR_drop (seq (r + 1)) (hseq_i0 (r + 1)) (hseq_ph (r + 1))
        have hstep : seq r + T.M ≤ seq (r + 1) := by
          rw [hseq_succ r]; exact hnextS_ge _
        have hanti_r : R (seq (r + 1)) ≤ R (seq r + T.M) := hR_anti hstep
        have hcast : ((r + 1 + 1 : ℕ) : ℝ) * ε₁ = ((r + 1 : ℕ) : ℝ) * ε₁ + ε₁ := by
          push_cast; ring
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((R (seq 0) - Lmin) / ε₁)
    have hN_mul : R (seq 0) - Lmin < ((N + 1 : ℕ) : ℝ) * ε₁ := by
      have hlt : R (seq 0) - Lmin < (N : ℝ) * ε₁ := (div_lt_iff₀ hε₁_pos).1 hN
      have hle : (N : ℝ) * ε₁ ≤ ((N + 1 : ℕ) : ℝ) * ε₁ := by push_cast; linarith
      exact hlt.trans_le hle
    have hlow : Lmin ≤ R (seq N + T.M) :=
      (hLmin _ (hmemS (seq N + T.M))).trans (le_ngpaRefVal_self F v T.M (seq N + T.M) T.hM)
    linarith [hiter N]
  · push Not at hex_one
    obtain ⟨N, hN⟩ := hex_one
    let i₁ : ℕ := max (max i₀ N) 1
    have hi₁_ge1 : 1 ≤ i₁ := le_max_right _ _
    have hph_two : ∀ i, i₁ ≤ i → T.phase i = .phaseTwo := by
      intro i hi
      have hne1 : T.phase i ≠ .phaseOne :=
        hN i ((le_max_right i₀ N).trans ((le_max_left _ 1).trans hi)) (hi₁_ge1.trans hi)
      rcases h : T.phase i with _ | _
      · exact absurd h hne1
      · rfl
    have hθ_const : ∀ i, i₁ ≤ i → T.θ i = T.θ i₁ := by
      intro i hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ, T.hθ_two (i₁ + d) (by omega) (hph_two (i₁ + d) (Nat.le_add_right i₁ d)),
          ih (Nat.le_add_right i₁ d)]
    let θ₁ : ℝ := T.θ i₁
    have hθ₁_pos : 0 < θ₁ := T.hθ_pos i₁
    have hfreq_lco := T.hlco_conv hG1 hG2 ⟨i₁, hi₁_ge1, hph_two⟩ (mul_pos hθ₁_pos hτ_pos)
    obtain ⟨i, hi_lt, hi_ge⟩ := (hfreq_lco.and_eventually (eventually_ge_atTop i₁)).exists
    have hem_ge : τ ≤ em i := hi₀ i ((le_max_left i₀ N).trans ((le_max_left _ 1).trans hi_ge))
    have hbr := T.hbranch_two i (hi₁_ge1.trans hi_ge) (hph_two i hi_ge)
    rw [hθ_const i hi_ge] at hbr
    have h1 : θ₁ * τ ≤ θ₁ * em i := mul_le_mul_of_nonneg_left hem_ge hθ₁_pos.le
    change θ₁ * em i ≤ P.pasaLocalError q ν (T.u i) at hbr
    linarith

/-- Convenience form of `frequently_errorMult0_lt` when `T.u 0 ∈ P.omega`
(since `T.u 1 = T.u 0`). -/
theorem frequently_errorMult0_lt_of_u0_mem (T : ModifiedPASATrace P hne ν q)
    (hu0 : T.u 0 ∈ P.omega) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ)
    {τ : ℝ} (hτ_pos : 0 < τ) :
    ∃ᶠ i in atTop,
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) < τ := by
  have hu1 := T.u_one_eq_u_zero hu0
  exact T.frequently_errorMult0_lt (hu1 ▸ hG1) (hu1 ▸ hG2) hτ_pos

/-- **Global convergence of Modified PASA**: under `(G1)` and `(G2)` at `(T.u 1, ν, q)` (with
`T.u 1 = P_Ω(T.u 0)`), every `ModifiedPASATrace` satisfies
`liminf_{i → ∞} E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1)) = 0` and either terminates finitely at a
stationary feasible iterate (`1 ≤ i` with `E_{m,0} = 0`) or maintains `0 < E_{m,0}` at all
`1 ≤ i` while `liminf E_{m,0} = 0`. -/
theorem modifiedPASA_terminates_or_liminf_errorMult0_eq_zero (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ) :
    Filter.liminf (fun i ↦
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) atTop = 0 ∧
    ((∃ i, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) = 0) ∨
      ∀ i, 1 ≤ i → 0 < P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) := by
  let em : ℕ → ℝ := fun i ↦
    P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1)
  have hlim_zero : Filter.liminf em atTop = 0 := by
    rw [Filter.liminf_eq]
    refine IsGreatest.csSup_eq ⟨Filter.eventually_atTop.2 ⟨1, fun i hi ↦ P.errorMult0_nonneg
      (P.pasaMultiplier_one_mem_domainD0 hne q ν _ (T.mem_omega hG1 hG2 hi))⟩, fun a ha ↦ ?_⟩
    by_contra hpos
    push Not at hpos
    obtain ⟨i, hlt, hle⟩ := ((T.frequently_errorMult0_lt hG1 hG2 hpos).and_eventually ha).exists
    linarith
  refine ⟨hlim_zero, ?_⟩
  by_cases hex : ∃ i, 1 ≤ i ∧ em i = 0
  · exact Or.inl hex
  · right
    intro i hi
    push Not at hex
    have hnn : 0 ≤ em i :=
      P.errorMult0_nonneg (P.pasaMultiplier_one_mem_domainD0 hne q ν _ (T.mem_omega hG1 hG2 hi))
    exact lt_of_le_of_ne hnn (Ne.symm (hex i hi))

/-- Convenience form of `modifiedPASA_terminates_or_liminf_errorMult0_eq_zero` when
`T.u 0 ∈ P.omega` (since `T.u 1 = T.u 0`). -/
theorem modifiedPASA_terminates_or_liminf_errorMult0_eq_zero_of_u0_mem
    (T : ModifiedPASATrace P hne ν q) (hu0 : T.u 0 ∈ P.omega) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ) :
    Filter.liminf (fun i ↦
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) atTop = 0 ∧
    ((∃ i, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) = 0) ∨
      ∀ i, 1 ≤ i → 0 < P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) := by
  have hu1 := T.u_one_eq_u_zero hu0
  exact T.modifiedPASA_terminates_or_liminf_errorMult0_eq_zero (hu1 ▸ hG1) (hu1 ▸ hG2)

/-- **Compact-$C^2$ specialization of Modified PASA global convergence**: when `P.omega` is compact
and `f, h` are $C^2$ on `P.omega`, every `ModifiedPASATrace` from any `u_0 ∈ ℝ^n` satisfies
`liminf_{i → ∞} E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1)) = 0`. -/
theorem modifiedPASA_of_isCompact_contDiff (T : ModifiedPASATrace P hne ν q)
    (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.h z) :
    Filter.liminf (fun i ↦
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) atTop = 0 ∧
    ((∃ i, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) = 0) ∨
      ∀ i, 1 ≤ i → 0 < P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1)) := by
  obtain ⟨Lmin, dMax, κ, hG1, hG2⟩ := P.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp
    (T.u 1) ν q T.αMin T.αMax hf hh
  exact T.modifiedPASA_terminates_or_liminf_errorMult0_eq_zero hG1 hG2

/-- Finite-step tolerance termination corollary for the NPASA Phase One global step:
for any tolerance `τ > 0`, there exists a finite index `i ≥ 1` (`T.u i ∈ P.omega`) where
`E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1)) ≤ τ`. -/
theorem exists_errorMult0_le_of_pos (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ i : ℕ, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
      (P.pasaMultiplier hne q ν (T.u i) 1) ≤ τ := by
  obtain ⟨i, hi_lt, hi1⟩ :=
    ((T.frequently_errorMult0_lt hG1 hG2 hτ).and_eventually (eventually_ge_atTop 1)).exists
  exact ⟨i, hi1, hi_lt.le⟩

/-- Convenience form of `exists_errorMult0_le_of_pos` when `T.u 0 ∈ P.omega`. -/
theorem exists_errorMult0_le_of_pos_of_u0_mem (T : ModifiedPASATrace P hne ν q)
    (hu0 : T.u 0 ∈ P.omega) {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 0) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 0) ν q dMax κ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ i : ℕ, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
      (P.pasaMultiplier hne q ν (T.u i) 1) ≤ τ := by
  have hu1 := T.u_one_eq_u_zero hu0
  exact T.exists_errorMult0_le_of_pos (hu1 ▸ hG1) (hu1 ▸ hG2) hτ

/-- Canonical execution trace of Modified PASA starting from an arbitrary initial guess
`u₀ ∈ ℝ^n` (with `u₁ = P_Ω(u₀)`), nonmonotone GPA lookback `M ≥ 1`, safeguarded spectral steps
`α_i ∈ [αMin, αMax]`, `η ∈ (0, 1)`, `δ ∈ (0, 1)`, initial branching parameter `θ₀ > 0`,
contraction factor `γ > 0`, undecided-empty test `shrinkPred` updating `θ ← γ * θ` in Phase 1,
and the constructive active-face LCO `P.activeFaceStep` in Phase 2. -/
def ofInitialWithShrink (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (hM : 1 ≤ M)
    (α : ℕ → ℝ) (shrinkPred : EuclideanSpace ℝ (Fin n) → Prop)
    {αMin αMax η δ θ₀ γ : ℝ} (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ₀ : 0 < θ₀) (hγ : 0 < γ) :
    ModifiedPASATrace P hne ν q :=
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
  let isTwo (θv : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
    θv * P.errorMult0 x (ν + (2 * q) • P.h x) (P.pasaMultiplier hne q ν x 1) ≤
      P.pasaLocalError q ν x
  let stepHist (k : ℕ) (prev : ℕ → EuclideanSpace ℝ (Fin n) × ℝ) :
      ℕ → EuclideanSpace ℝ (Fin n) × ℝ :=
    let x := (prev k).1
    let θv := (prev k).2
    @ite _ (isTwo θv x) (Classical.propDecidable _)
      (Function.update prev (k + 1) (P.activeFaceStep q ν η δ x, θv))
      (let xNext := x +
         (η ^ ngpaBacktrackExp P hne ν q (fun j ↦ (prev j).1) M hM η δ (α (k + 1)) k) •
           (P.pasaProj hne q ν x (α (k + 1)) - x)
       Function.update prev (k + 1)
         (xNext, @ite _ (shrinkPred xNext ∧ ¬ isTwo θv xNext) (Classical.propDecidable _)
           (γ * θv) θv))
  let u₁ := GameTheory.hilbertProjection P.omega hne P.isClosed_omega.isComplete P.convex_omega u₀
  let vHist : ℕ → ℕ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun k ↦ Nat.rec (fun _ ↦ (u₁, θ₀)) stepHist k
  let v : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦ vHist k k
  have hvHist_stable : ∀ k j, j ≤ k → vHist k j = vHist j j := fun k ↦ by
    induction k with
    | zero => intro j hj; rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro j hj
      rcases Nat.le_succ_iff.1 hj with hle | rfl
      · change stepHist k (vHist k) j = vHist j j
        dsimp only [stepHist]
        split_ifs <;> rw [Function.update_of_ne (by omega)] <;> exact ih j hle
      · rfl
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Nat.casesOn k u₀ fun j ↦ (v j).1
  let θSeq : ℕ → ℝ := fun k ↦ Nat.casesOn k θ₀ fun j ↦ (v j).2
  let ph : ℕ → PASAPhase := fun k ↦
    Nat.casesOn k .phaseOne fun j ↦
      @ite _ (isTwo (θSeq (j + 1)) (uSeq (j + 1))) (Classical.propDecidable _) .phaseTwo .phaseOne
  have hv_θ_pos : ∀ k, 0 < (v k).2 := fun k ↦ by
    induction k with
    | zero => exact hθ₀
    | succ k ih =>
      change 0 < (stepHist k (vHist k) (k + 1)).2
      dsimp only [stepHist]
      split_ifs <;> rw [Function.update_self]
      · exact ih
      · exact mul_pos hγ ih
      · exact ih
  have hθ_pos : ∀ i, 0 < θSeq i := fun i ↦ by
    cases i with | zero => exact hθ₀ | succ k => exact hv_θ_pos k
  have hph_isTwo : ∀ k, ph (k + 1) = .phaseTwo → isTwo (v k).2 (v k).1 := fun k hph ↦ by
    change @ite PASAPhase (isTwo (v k).2 (v k).1) (Classical.propDecidable _)
      .phaseTwo .phaseOne = .phaseTwo at hph
    by_contra hnot
    simp only [show ¬ isTwo (v k).2 (v k).1 from hnot, ↓reduceIte] at hph
    cases hph
  have hstep1 : ∀ i, 1 ≤ i → ph i = .phaseOne →
      uSeq (i + 1) =
        uSeq i + (η ^ ngpaBacktrackExp P hne ν q (fun k ↦ uSeq (k + 1)) M hM η δ (α i) (i - 1)) •
          (P.pasaProj hne q ν (uSeq i) (α i) - uSeq i) := fun i hi hph ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
    have hnot : ¬ isTwo (vHist k k).2 (vHist k k).1 := fun h ↦ by
      change @ite PASAPhase (isTwo (v k).2 (v k).1) (Classical.propDecidable _)
        .phaseTwo .phaseOne = .phaseOne at hph
      simp only [show isTwo (v k).2 (v k).1 from h, ↓reduceIte] at hph
      cases hph
    have href_eq :
        ngpaRefVal F (fun j ↦ (vHist k j).1) M k hM =
          ngpaRefVal F (fun j ↦ uSeq (j + 1)) M k hM := by
      rw [ngpaRefVal_def, ngpaRefVal_def]
      exact Finset.sup'_congr _ rfl fun j _ ↦ by
        rw [hvHist_stable k (k - j) (Nat.sub_le k j)]
    have hexp_eq :
        ngpaBacktrackExp P hne ν q (fun j ↦ (vHist k j).1) M hM η δ (α (k + 1)) k =
          ngpaBacktrackExp P hne ν q (fun j ↦ uSeq (j + 1)) M hM η δ (α (k + 1)) k := by
      rw [ngpaBacktrackExp_def, ngpaBacktrackExp_def, hvHist_stable k k le_rfl, href_eq]
    change (stepHist k (vHist k) (k + 1)).1 = _
    dsimp only [stepHist]
    simp only [hnot, ↓reduceIte, Function.update_self, hexp_eq]; rfl
  have hstep2 : ∀ i, 1 ≤ i → ph i = .phaseTwo →
      uSeq (i + 1) = P.activeFaceStep q ν η δ (uSeq i) := fun i hi hph ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
    have htwo : isTwo (vHist k k).2 (vHist k k).1 := hph_isTwo k hph
    change (stepHist k (vHist k) (k + 1)).1 = _
    dsimp only [stepHist]
    simp only [htwo, ↓reduceIte, Function.update_self]; rfl
  have hd0_err : ∀ {Lmin dMax : ℝ} {x : EuclideanSpace ℝ (Fin n)},
      P.HasBoundG1 hne (uSeq 1) ν q αMin αMax Lmin dMax → dMax = 0 →
      x ∈ P.levelSetS (uSeq 1) ν q → P.pasaLocalError q ν x = 0 := by
    intro Lmin dMax x hG1 hd0 hxS
    have hmem : P.pasaProj hne q ν x (α 0) - x ∈
        P.searchDirSetD hne (uSeq 1) ν q αMin αMax := ⟨x, hxS, α 0, hα_mem 0, rfl⟩
    have hle := (P.hasBoundG1_iff _ _ _ _ _ _ _ _).1 hG1 |>.2.2 _ hmem
    rw [hd0] at hle
    exact P.pasaLocalError_eq_zero_of_pasaProj_one_eq_self hne q ν hxS.1
      ((P.pasaProj_eq_self_iff_one hne q ν x (hαMin.trans_le (hα_mem 0).1)).1
        (sub_eq_zero.1 (norm_le_zero_iff.1 hle)))
  have hlco_step : ∀ {Lmin dMax κ : ℝ},
      P.HasBoundG1 hne (uSeq 1) ν q αMin αMax Lmin dMax →
      P.HasLipschitzGradG2 (uSeq 1) ν q dMax κ →
      ∀ i, 1 ≤ i → ph i = .phaseTwo → uSeq i ∈ P.levelSetS (uSeq 1) ν q →
      uSeq (i + 1) ∈ P.omega ∧
        P.augLagrangian q (uSeq (i + 1)) ν ≤ P.augLagrangian q (uSeq i) ν := by
    intro Lmin dMax κ hG1 hG2 i hi hph hiS
    rw [hstep2 i hi hph]
    obtain ⟨hdMax_nn, _, _⟩ := (P.hasBoundG1_iff _ _ _ _ _ _ _ _).1 hG1
    rcases hdMax_nn.eq_or_lt with hd0 | hd_pos
    · have he0 := hd0_err hG1 hd0.symm hiS; simp [NLProblem.activeFaceStep, he0, hiS.1]
    · have hspec := P.activeFaceStep_spec_of_hasLipschitzGradG2 hd_pos hG2 hη0 hη1 hδ0 hδ1 hiS
      exact ⟨hspec.1.1, hspec.2.1⟩
  have hlco_conv : ∀ {Lmin dMax κ : ℝ},
      P.HasBoundG1 hne (uSeq 1) ν q αMin αMax Lmin dMax →
      P.HasLipschitzGradG2 (uSeq 1) ν q dMax κ →
      (∃ i₁, 1 ≤ i₁ ∧ ∀ i ≥ i₁, ph i = .phaseTwo) →
      ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ i in atTop, P.pasaLocalError q ν (uSeq i) < τ := by
    intro Lmin dMax κ hG1 hG2 ⟨i₁, hi₁, htwo_all⟩ τ hτ_pos
    let w : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ uSeq (j + 1)
    have hw_mem : ∀ j, w j ∈ P.levelSetS (uSeq 1) ν q := fun j ↦ by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _ | k'
        · exact P.self_mem_levelSetS (GameTheory.hilbertProjection_mem P.omega hne
            P.isClosed_omega.isComplete P.convex_omega u₀) ν q
        · have hk'_all : ∀ r ≤ k', w r ∈ P.levelSetS (uSeq 1) ν q :=
            fun r hr ↦ ih r (Nat.lt_succ_of_le hr)
          have hFref : ngpaRefVal F w M k' hM ≤ F (uSeq 1) :=
            ngpaRefVal_le_of_window (M := M) (hM := hM) fun r hr ↦ (hk'_all r hr).2
          rcases hph : ph (k' + 1) with _ | _
          · have hst := hstep1 (k' + 1) (Nat.succ_pos k') hph
            change w (k' + 1) = w k' +
              (η ^ ngpaBacktrackExp P hne ν q w M hM η δ (α (k' + 1)) k') •
                (P.pasaProj hne q ν (w k') (α (k' + 1)) - w k') at hst
            rw [hst]
            by_cases hfix : P.pasaProj hne q ν (w k') (α (k' + 1)) = w k'
            · rw [hfix, sub_self, smul_zero, add_zero]; exact hk'_all k' le_rfl
            · exact (ngpa_armijo_step_exists hne hG1 hG2 (hk'_all k' le_rfl) hFref
                hαMin (hα_mem (k' + 1)) hη0 hη1 hδ0 hδ1 hfix).2.2.2
          · obtain ⟨hω, hle⟩ := hlco_step hG1 hG2 (k' + 1) (Nat.succ_pos k') hph (hk'_all k' le_rfl)
            exact ⟨hω, hle.trans (hk'_all k' le_rfl).2⟩
    obtain ⟨hdMax_nn, hLmin, _⟩ := (P.hasBoundG1_iff _ _ _ _ _ _ _ _).1 hG1
    obtain ⟨hκ_pos, _, _⟩ := (P.hasLipschitzGradG2_iff _ _ _ _ _).1 hG2
    have hu_mem : ∀ i, 1 ≤ i → uSeq i ∈ P.levelSetS (uSeq 1) ν q := fun i hi ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
      exact hw_mem k
    rcases hdMax_nn.eq_or_lt with hd0 | hd_pos
    · refine (Filter.eventually_atTop.2 ⟨1, fun i hi ↦ ?_⟩).frequently
      rw [hd0_err hG1 hd0.symm (hu_mem i hi)]; exact hτ_pos
    by_contra hnot
    rw [Filter.not_frequently] at hnot; simp only [not_lt] at hnot
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hnot
    let j₁ : ℕ := max i₁ (max i₀ 1)
    have hj₁_ge1 : 1 ≤ j₁ := (le_max_right i₀ 1).trans (le_max_right i₁ _)
    have hanti_tail : ∀ a b, j₁ ≤ a → a ≤ b → F (uSeq b) ≤ F (uSeq a) := fun a b ha hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ]
        have hph := htwo_all (a + d) ((le_max_left _ _).trans (ha.trans (Nat.le_add_right a d)))
        exact (hlco_step hG1 hG2 (a + d) (by omega) hph (hu_mem (a + d) (by omega))).2.trans
          (ih (Nat.le_add_right a d))
    let c₂ : ℝ := min 1 (2 * η * (1 - δ) / κ)
    have hc₂_pos : 0 < c₂ :=
      lt_min zero_lt_one (div_pos (mul_pos (mul_pos two_pos hη0) (sub_pos.2 hδ1)) hκ_pos)
    let ε₂ : ℝ := δ * min (c₂ * τ ^ 2) (η * dMax * τ)
    have hε₂_pos : 0 < ε₂ :=
      mul_pos hδ0 (lt_min (mul_pos hc₂_pos (sq_pos_of_pos hτ_pos))
        (mul_pos (mul_pos hη0 hd_pos) hτ_pos))
    have hstep_dec : ∀ i, j₁ ≤ i →
        (P.activeFinset (uSeq i)).card < (P.activeFinset (uSeq (i + 1))).card ∨
        F (uSeq (i + 1)) ≤ F (uSeq i) - ε₂ := fun i hi ↦ by
      have he_ge : τ ≤ P.pasaLocalError q ν (uSeq i) :=
        hi₀ i ((le_max_left i₀ 1).trans ((le_max_right _ _).trans hi))
      have hspec := P.activeFaceStep_spec_of_hasLipschitzGradG2 hd_pos hG2 hη0 hη1 hδ0 hδ1
        (hu_mem i (hj₁_ge1.trans hi))
      dsimp only at hspec
      rw [← hstep2 i (hj₁_ge1.trans hi) (htwo_all i ((le_max_left _ _).trans hi))] at hspec
      rcases hspec.2.2 with ⟨he0, _⟩ | ⟨_, hcard | hdec⟩
      · exfalso; linarith
      · exact Or.inl hcard
      · right
        have hsq : τ ^ 2 ≤ (P.pasaLocalError q ν (uSeq i)) ^ 2 :=
          pow_le_pow_left₀ hτ_pos.le he_ge 2
        have hmin_le := min_le_min (mul_le_mul_of_nonneg_left hsq hc₂_pos.le)
          (mul_le_mul_of_nonneg_left he_ge (mul_nonneg hη0.le hd_pos.le))
        have hmul := mul_le_mul_of_nonneg_left hmin_le hδ0.le
        dsimp only [F, ε₂, c₂] at hdec hmul ⊢; linarith
    have hblock_dec : ∀ k, j₁ ≤ k → F (uSeq (k + (m + 1))) ≤ F (uSeq k) - ε₂ := fun k hk ↦ by
      by_cases hex : ∃ j ∈ Finset.range (m + 1),
          F (uSeq (k + j + 1)) ≤ F (uSeq (k + j)) - ε₂
      · obtain ⟨j, hj, hdecj⟩ := hex
        rw [Finset.mem_range] at hj
        have h1 : F (uSeq (k + (m + 1))) ≤ F (uSeq (k + j + 1)) :=
          hanti_tail (k + j + 1) (k + (m + 1)) (by omega) (by omega)
        have h2 : F (uSeq (k + j)) ≤ F (uSeq k) := hanti_tail k (k + j) hk (by omega)
        linarith
      · push Not at hex
        have hinc : ∀ j ∈ Finset.range (m + 1),
            (P.activeFinset (uSeq (k + j))).card <
              (P.activeFinset (uSeq (k + j + 1))).card := fun j hj ↦
          (hstep_dec (k + j) (by omega)).resolve_right (not_le_of_gt (hex j hj))
        have hchain : ∀ t ≤ m + 1, t ≤ (P.activeFinset (uSeq (k + t))).card := fun t ht ↦ by
          induction t with
          | zero => exact Nat.zero_le _
          | succ t iht =>
            have hstep_t := hinc t (Finset.mem_range.2 ht)
            rw [show k + t + 1 = k + (t + 1) by omega] at hstep_t
            have hle_t := iht (Nat.le_of_succ_le ht); omega
        have hm1 : m + 1 ≤ (P.activeFinset (uSeq (k + (m + 1)))).card := hchain (m + 1) le_rfl
        have hle_m := P.card_activeFinset_le (uSeq (k + (m + 1))); omega
    have hiter : ∀ t : ℕ, F (uSeq (j₁ + t * (m + 1))) ≤ F (uSeq j₁) - (t : ℝ) * ε₂ := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show j₁ + (t + 1) * (m + 1) = (j₁ + t * (m + 1)) + (m + 1) by ring]
        have hdrop := hblock_dec (j₁ + t * (m + 1)) (Nat.le_add_right _ _)
        have hcast : ((t + 1 : ℕ) : ℝ) * ε₂ = (t : ℝ) * ε₂ + ε₂ := by push_cast; ring
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((F (uSeq j₁) - Lmin) / ε₂)
    have hN_mul : F (uSeq j₁) - Lmin < (N : ℝ) * ε₂ := (div_lt_iff₀ hε₂_pos).1 hN
    have hlow : Lmin ≤ F (uSeq (j₁ + N * (m + 1))) := hLmin _ (hu_mem _ (by omega))
    linarith [hiter N]
  { u := uSeq, α := α, phase := ph, θ := θSeq, M := M, αMin := αMin, αMax := αMax
    η := η, δ := δ, hM := hM, hαMin := hαMin, hα_mem := hα_mem, hη0 := hη0, hη1 := hη1
    hδ0 := hδ0, hδ1 := hδ1, hθ_pos := hθ_pos, hu1 := rfl, hstep_one := hstep1
    hlco_step := hlco_step, hlco_conv := hlco_conv
    hθ_two := fun i hi hph ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
      have htwo : isTwo (vHist k k).2 (vHist k k).1 := hph_isTwo k hph
      change (stepHist k (vHist k) (k + 1)).2 = (v k).2
      dsimp only [stepHist]
      simp only [htwo, ↓reduceIte, Function.update_self]; rfl
    hbranch_two := fun i hi hph ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
      exact hph_isTwo k hph }

private lemma gpaStep_mem_omega (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.omega)
    {η α : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (j : ℕ) :
    x + (η ^ j) • (P.pasaProj hne q ν x α - x) ∈ P.omega := by
  have hs0 : 0 ≤ η ^ j := pow_nonneg hη0 _
  have hs1 : η ^ j ≤ 1 := pow_le_one₀ hη0 hη1
  have heq : x + (η ^ j) • (P.pasaProj hne q ν x α - x) =
      (1 - η ^ j) • x + (η ^ j) • P.pasaProj hne q ν x α := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [heq]
  exact P.convex_omega hx (P.pasaProj_mem_omega hne q ν _ _) (sub_nonneg.2 hs1) hs0
    (sub_add_cancel 1 (η ^ j))

section OfInitialLemmas
variable (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ)
  (u₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ)
  (sp : EuclideanSpace ℝ (Fin n) → Prop) {αMin αMax η δ θ₀ θ γ : ℝ} (hαMin : 0 < αMin)
  (hα : ∀ i, α i ∈ Icc αMin αMax) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
  (hθ₀ : 0 < θ₀) (hγ : 0 < γ)

@[simp] theorem ofInitialWithShrink_u_zero :
    (ofInitialWithShrink P hne ν q u₀ M hM α sp hαMin hα hη0 hη1 hδ0 hδ1 hθ₀ hγ).u 0 = u₀ := rfl

@[simp] theorem ofInitialWithShrink_u_one :
    (ofInitialWithShrink P hne ν q u₀ M hM α sp hαMin hα hη0 hη1 hδ0 hδ1 hθ₀ hγ).u 1 =
      GameTheory.hilbertProjection P.omega hne P.isClosed_omega.isComplete
        P.convex_omega u₀ := rfl

@[simp] theorem ofInitialWithShrink_θ_zero :
    (ofInitialWithShrink P hne ν q u₀ M hM α sp hαMin hα hη0 hη1 hδ0 hδ1 hθ₀ hγ).θ 0 = θ₀ := rfl

@[simp] theorem ofInitialWithShrink_θ_one :
    (ofInitialWithShrink P hne ν q u₀ M hM α sp hαMin hα hη0 hη1 hδ0 hδ1 hθ₀ hγ).θ 1 = θ₀ := rfl

/-- Unconditional polyhedral feasibility `u i ∈ P.omega` (`i ≥ 1`) for
`ModifiedPASATrace.ofInitialWithShrink`. -/
theorem ofInitialWithShrink_mem_omega {i : ℕ} (hi : 1 ≤ i) :
    (ofInitialWithShrink P hne ν q u₀ M hM α sp hαMin hα hη0 hη1 hδ0 hδ1 hθ₀ hγ).u i ∈
      P.omega := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  clear hi
  dsimp only [ofInitialWithShrink]
  induction k with
  | zero =>
    exact GameTheory.hilbertProjection_mem P.omega hne P.isClosed_omega.isComplete P.convex_omega _
  | succ k ih =>
    dsimp only
    split_ifs <;> rw [Function.update_self]
    · exact (P.activeFaceStep_mem_omega_and_activeSet_subset hη0.le hη1.le ih).1
    · exact gpaStep_mem_omega P hne ν q ih hη0.le hη1.le _
    · exact gpaStep_mem_omega P hne ν q ih hη0.le hη1.le _

/-- Canonical execution trace of Modified PASA starting from `u₀ ∈ ℝ^n` with nonmonotone GPA
lookback `M ≥ 1`, safeguarded spectral steps `α_i ∈ [αMin, αMax]`, `η ∈ (0, 1)`, `δ ∈ (0, 1)`, and
constant branching parameter `θ > 0`. -/
def ofInitial (hθ0 : 0 < θ) : ModifiedPASATrace P hne ν q :=
  ofInitialWithShrink P hne ν q u₀ M hM α (fun _ ↦ False)
    hαMin hα hη0 hη1 hδ0 hδ1 hθ0 zero_lt_one

@[simp] theorem ofInitial_u_zero (hθ0 : 0 < θ) :
    (ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).u 0 = u₀ := rfl

@[simp] theorem ofInitial_u_one (hθ0 : 0 < θ) :
    (ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).u 1 =
      GameTheory.hilbertProjection P.omega hne P.isClosed_omega.isComplete
        P.convex_omega u₀ := rfl

@[simp] theorem ofInitial_θ_zero (hθ0 : 0 < θ) :
    (ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).θ 0 = θ := rfl

@[simp] theorem ofInitial_θ_one (hθ0 : 0 < θ) :
    (ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).θ 1 = θ := rfl

theorem ofInitial_θ_eq (hθ0 : 0 < θ) (i : ℕ) :
    (ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).θ i = θ := by
  cases i with
  | zero => rfl
  | succ k =>
    dsimp only [ofInitial, ofInitialWithShrink]
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only
      split_ifs with h1 h2
      · rw [Function.update_self]; exact ih
      · exact False.elim h2.1
      · rw [Function.update_self]; exact ih

/-- Unconditional polyhedral feasibility `u i ∈ P.omega` (`i ≥ 1`) for
`ModifiedPASATrace.ofInitial`. -/
theorem ofInitial_mem_omega (hθ0 : 0 < θ) {i : ℕ} (hi : 1 ≤ i) :
    (ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).u i ∈ P.omega :=
  ofInitialWithShrink_mem_omega P hne ν q u₀ M hM α (fun _ ↦ False)
    hαMin hα hη0 hη1 hδ0 hδ1 hθ0 zero_lt_one hi

end OfInitialLemmas

end ModifiedPASATrace

end Papers.arxiv_2107_07479
