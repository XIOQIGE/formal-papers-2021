module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.EndpointClassification
public import Papers.arxiv_2101_04412.FiberSolutions
public import Papers.arxiv_2101_04412.GrushinDifferential

/-!
# Weyl Bridge for the Grushin Fiber Operators $A_\alpha(\xi)$

This module bridges the explicit Section 4 fundamental solutions and weighted $L^2$ endpoint
classification of `Papers.«arxiv-2101.04412».FiberSolutions` and
`Papers.«arxiv-2101.04412».EndpointClassification` with Weyl's limit-point / limit-circle essential
self-adjointness criterion on $(0, \infty)$ in `PaperLib.Analysis.Spectral.TitchmarshWeyl`,
proving that for every $(\alpha, \xi) \in \mathbb{R}^2$,
`(grushinFiberOp α ξ).IsEssentiallySelfAdjoint ↔ IsBothEndpointsLimitPoint α ξ`
(and the corresponding trivial-deficiency equivalences).

## Main results

* `Papers.«arxiv-2101.04412».isSchrodingerSolOn_grushinFiberSol1` and
  `Papers.«arxiv-2101.04412».isSchrodingerSolOn_grushinFiberSol2`: the explicit fundamental
  solutions `grushinFiberSol1 α ξ` and `grushinFiberSol2 α ξ` are Carathéodory solutions of
  $-u'' - V_{\alpha,\xi} u = 0$ on $(0, \infty)$.
* `Papers.«arxiv-2101.04412».isLimitPointZero_neg_grushinFiberPotential_iff` and
  `Papers.«arxiv-2101.04412».isLimitPointInfty_neg_grushinFiberPotential_iff`: identification of
  `TitchmarshWeyl.IsLimitPointZero` and `TitchmarshWeyl.IsLimitPointInfty` for $-V_{\alpha,\xi}$
  with `IsEndpointLimitPointAtZero α ξ` and `IsEndpointLimitPointAtInfty α ξ`.
* `Papers.«arxiv-2101.04412».deficiencyPlus_grushinFiberOp_eq_bot_iff`,
  `Papers.«arxiv-2101.04412».deficiencyMinus_grushinFiberOp_eq_bot_iff`,
  `Papers.«arxiv-2101.04412».deficiencyIndexPlus_grushinFiberOp_eq_zero_iff`,
  `Papers.«arxiv-2101.04412».deficiencyIndexMinus_grushinFiberOp_eq_zero_iff`, and
  `Papers.«arxiv-2101.04412».isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint`:
  exact characterizations of trivial deficiency indices and essential self-adjointness of
  $A_\alpha(\xi)$ via `IsBothEndpointsLimitPoint α ξ` (`Quantum_confinement.tex:430, 451`).
-/

public section

open Complex MeasureTheory Set
open scoped LinearPMap

noncomputable section

namespace Papers.arxiv_2101_04412

private lemma continuousOn_neg_grushinFiberPotential (α ξ : ℝ) :
    ContinuousOn (fun x : ℝ ↦ -grushinFiberPotential α ξ x) (Ioi (0 : ℝ)) := by
  intro x hx
  simp only [grushinFiberPotential_def, neg_sub]
  have hx_ne : x ≠ 0 := hx.ne'
  have h1 : ContinuousAt (fun t : ℝ ↦ α * (2 + α) / (4 * t ^ 2)) x :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx_ne))
  have h2 : ContinuousAt (fun t : ℝ ↦ -(ξ ^ 2) * t ^ (2 * α)) x :=
    continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hx_ne))
  exact (h1.sub h2).continuousWithinAt

theorem locallyIntegrableOn_neg_grushinFiberPotential (α ξ : ℝ) :
    LocallyIntegrableOn (fun x : ℝ ↦ -grushinFiberPotential α ξ x) (Ioi (0 : ℝ)) volume :=
  TitchmarshWeyl.locallyIntegrableOn_of_sq
    (neg_grushinFiberPotential_aestronglyMeasurable α ξ)
    (neg_grushinFiberPotential_sq_locallyIntegrableOn α ξ)

/-- Lifting any classical $C^2$ solution `φ` of the Sturm–Liouville fiber ODE on $(0, \infty)$
to $\mathbb{C}$ produces a Carathéodory solution of `-u'' + (-V_{α,ξ}) u = 0` on `(0, ∞)`. -/
theorem isSchrodingerSolOn_of_isFiberODESolution (α ξ : ℝ) {φ : ℝ → ℝ}
    (hφ : IsFiberODESolution α ξ φ) :
    TitchmarshWeyl.IsSchrodingerSolOn (fun x : ℝ ↦ -grushinFiberPotential α ξ x) 0
      (fun x : ℝ ↦ (φ x : ℂ)) (fun x : ℝ ↦ ((deriv φ x : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  rw [isFiberODESolution_def] at hφ
  refine TitchmarshWeyl.IsSchrodingerSolOn.of_hasDerivWithinAt ordConnected_Ioi
    (continuousOn_neg_grushinFiberPotential α ξ) ?_ ?_
  · intro x hx
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (hφ.1 x hx).hasDerivAt).hasDerivWithinAt
  · intro x hx
    have hd2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hφ.2.1 x hx).hasDerivAt
    have hode := hφ.2.2 x hx
    rw [grushinFiberDiffExpr_def] at hode
    have hval : deriv (deriv φ) x = -grushinFiberPotential α ξ x * φ x := by linarith
    have heq : Complex.ofRealCLM (deriv (deriv φ) x) =
        (((-grushinFiberPotential α ξ x : ℝ) : ℂ) - 0) * (φ x : ℂ) := by
      change ((deriv (deriv φ) x : ℝ) : ℂ) = _
      rw [hval]
      push_cast
      ring
    exact (heq ▸ hd2).hasDerivWithinAt

theorem isSchrodingerSolOn_grushinFiberSol1 (α ξ : ℝ) :
    TitchmarshWeyl.IsSchrodingerSolOn (fun x : ℝ ↦ -grushinFiberPotential α ξ x) 0
      (fun x : ℝ ↦ (grushinFiberSol1 α ξ x : ℂ))
      (fun x : ℝ ↦ ((deriv (grushinFiberSol1 α ξ) x : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
  isSchrodingerSolOn_of_isFiberODESolution α ξ (isFiberODESolution_grushinFiberSol1 α ξ)

theorem isSchrodingerSolOn_grushinFiberSol2 (α ξ : ℝ) :
    TitchmarshWeyl.IsSchrodingerSolOn (fun x : ℝ ↦ -grushinFiberPotential α ξ x) 0
      (fun x : ℝ ↦ (grushinFiberSol2 α ξ x : ℂ))
      (fun x : ℝ ↦ ((deriv (grushinFiberSol2 α ξ) x : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
  isSchrodingerSolOn_of_isFiberODESolution α ξ (isFiberODESolution_grushinFiberSol2 α ξ)

theorem scalarWronskian_grushinFiberSol_one_ne_zero (α ξ : ℝ) :
    TauCeti.scalarWronskian
      (fun x : ℝ ↦ (grushinFiberSol1 α ξ x : ℂ))
      (fun x : ℝ ↦ ((deriv (grushinFiberSol1 α ξ) x : ℝ) : ℂ))
      (fun x : ℝ ↦ (grushinFiberSol2 α ξ x : ℂ))
      (fun x : ℝ ↦ ((deriv (grushinFiberSol2 α ξ) x : ℝ) : ℂ)) 1 ≠ 0 := by
  rw [TauCeti.scalarWronskian_apply]
  have hne := wronskian_grushinFiberSol_ne_zero α ξ one_pos
  rw [wronskian_apply] at hne
  exact_mod_cast hne

private lemma memLp_two_coe_real_iff {φ : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hcont : ContinuousOn φ S) :
    MemLp (fun x : ℝ ↦ (φ x : ℂ)) 2 (volume.restrict S) ↔
      IntegrableOn (fun x : ℝ ↦ (φ x) ^ 2) S volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (φ x : ℂ)) (volume.restrict S) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont).aestronglyMeasurable hS
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine integrableOn_congr_fun (fun x _ ↦ ?_) hS
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma memLp_Ioo_grushinFiberSol1_iff (α ξ : ℝ) :
    MemLp (fun x : ℝ ↦ (grushinFiberSol1 α ξ x : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↔
      MemWeightedL2NearZero α (grushinReducedSol1 α ξ) := by
  have h1 := ((isFiberODESolution_def _ _ _).mp
    (isFiberODESolution_grushinFiberSol1 α ξ)).1
  have hcont : ContinuousOn (grushinFiberSol1 α ξ) (Ioo (0 : ℝ) 1) := fun x hx ↦
    (h1 x hx.1).continuousAt.continuousWithinAt
  rw [memLp_two_coe_real_iff measurableSet_Ioo hcont, grushinFiberSol1_def,
    integrableOn_grushinGaugeMap_sq_Ioo_iff]

private lemma memLp_Ioo_grushinFiberSol2_iff (α ξ : ℝ) :
    MemLp (fun x : ℝ ↦ (grushinFiberSol2 α ξ x : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↔
      MemWeightedL2NearZero α (grushinReducedSol2 α ξ) := by
  have h1 := ((isFiberODESolution_def _ _ _).mp
    (isFiberODESolution_grushinFiberSol2 α ξ)).1
  have hcont : ContinuousOn (grushinFiberSol2 α ξ) (Ioo (0 : ℝ) 1) := fun x hx ↦
    (h1 x hx.1).continuousAt.continuousWithinAt
  rw [memLp_two_coe_real_iff measurableSet_Ioo hcont, grushinFiberSol2_def,
    integrableOn_grushinGaugeMap_sq_Ioo_iff]

private lemma memLp_Ioi_grushinFiberSol1_iff (α ξ : ℝ) :
    MemLp (fun x : ℝ ↦ (grushinFiberSol1 α ξ x : ℂ)) 2 (volume.restrict (Ioi (1 : ℝ))) ↔
      MemWeightedL2NearInfty α (grushinReducedSol1 α ξ) := by
  have h1 := ((isFiberODESolution_def _ _ _).mp
    (isFiberODESolution_grushinFiberSol1 α ξ)).1
  have hcont : ContinuousOn (grushinFiberSol1 α ξ) (Ioi (1 : ℝ)) := fun x (hx : 1 < x) ↦
    (h1 x (zero_lt_one.trans hx)).continuousAt.continuousWithinAt
  rw [memLp_two_coe_real_iff measurableSet_Ioi hcont, grushinFiberSol1_def,
    integrableOn_grushinGaugeMap_sq_Ioi_iff]

private lemma memLp_Ioi_grushinFiberSol2_iff (α ξ : ℝ) :
    MemLp (fun x : ℝ ↦ (grushinFiberSol2 α ξ x : ℂ)) 2 (volume.restrict (Ioi (1 : ℝ))) ↔
      MemWeightedL2NearInfty α (grushinReducedSol2 α ξ) := by
  have h1 := ((isFiberODESolution_def _ _ _).mp
    (isFiberODESolution_grushinFiberSol2 α ξ)).1
  have hcont : ContinuousOn (grushinFiberSol2 α ξ) (Ioi (1 : ℝ)) := fun x (hx : 1 < x) ↦
    (h1 x (zero_lt_one.trans hx)).continuousAt.continuousWithinAt
  rw [memLp_two_coe_real_iff measurableSet_Ioi hcont, grushinFiberSol2_def,
    integrableOn_grushinGaugeMap_sq_Ioi_iff]

private lemma isEndpointLimitCircleAtZero_iff_memWeightedL2 (α ξ : ℝ) :
    IsEndpointLimitCircleAtZero α ξ ↔
      MemWeightedL2NearZero α (grushinReducedSol1 α ξ) ∧
        MemWeightedL2NearZero α (grushinReducedSol2 α ξ) := by
  rw [isEndpointLimitCircleAtZero_def]
  by_cases hξ : ξ = 0
  · subst hξ
    by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_zero_freq, grushinReducedSol2_zero_neg_one,
        reducedSolZero1_def, reducedSolZeroCrit2_def]
      simp
    · rw [grushinReducedSol1_zero_freq, grushinReducedSol2_zero_of_ne_neg_one hα,
        reducedSolZero1_def, reducedSolZero2_def]
      simp [hα]
  · by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_nonzero_neg_one hξ, grushinReducedSol2_nonzero_neg_one hξ,
        reducedSolCrit1_def, reducedSolCrit2_def]
      simp [hξ]
    · rw [grushinReducedSol1_nonzero_of_ne_neg_one hα hξ,
        grushinReducedSol2_nonzero_of_ne_neg_one hα hξ,
        reducedSolNonzero1_def, reducedSolNonzero2_def]
      simp [hξ, hα]

private lemma isEndpointLimitCircleAtInfty_iff_memWeightedL2 (α ξ : ℝ) :
    IsEndpointLimitCircleAtInfty α ξ ↔
      MemWeightedL2NearInfty α (grushinReducedSol1 α ξ) ∧
        MemWeightedL2NearInfty α (grushinReducedSol2 α ξ) := by
  rw [isEndpointLimitCircleAtInfty_def]
  by_cases hξ : ξ = 0
  · subst hξ
    by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_zero_freq, grushinReducedSol2_zero_neg_one,
        reducedSolZero1_def, reducedSolZeroCrit2_def]
      simp
    · rw [grushinReducedSol1_zero_freq, grushinReducedSol2_zero_of_ne_neg_one hα,
        reducedSolZero1_def, reducedSolZero2_def]
      simp [hα]
  · by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_nonzero_neg_one hξ, grushinReducedSol2_nonzero_neg_one hξ,
        reducedSolCrit1_def, reducedSolCrit2_def]
      simp [hξ]
    · rw [grushinReducedSol1_nonzero_of_ne_neg_one hα hξ,
        grushinReducedSol2_nonzero_of_ne_neg_one hα hξ,
        reducedSolNonzero1_def, reducedSolNonzero2_def]
      simp [hξ, hα]

/-- Equivalence between Weyl's analytical limit-point condition `TitchmarshWeyl.IsLimitPointZero`
for $-V_{\alpha,\xi}$ and the Section 4 classification predicate
`IsEndpointLimitPointAtZero α ξ`. -/
theorem isLimitPointZero_neg_grushinFiberPotential_iff (α ξ : ℝ) :
    TitchmarshWeyl.IsLimitPointZero (fun x : ℝ ↦ -grushinFiberPotential α ξ x) ↔
      IsEndpointLimitPointAtZero α ξ := by
  rw [TitchmarshWeyl.isLimitPointZero_iff_not_both_memLp_Ioo
      (locallyIntegrableOn_neg_grushinFiberPotential α ξ)
      (isSchrodingerSolOn_grushinFiberSol1 α ξ)
      (isSchrodingerSolOn_grushinFiberSol2 α ξ)
      (scalarWronskian_grushinFiberSol_one_ne_zero α ξ),
    memLp_Ioo_grushinFiberSol1_iff, memLp_Ioo_grushinFiberSol2_iff,
    ← isEndpointLimitCircleAtZero_iff_memWeightedL2, isEndpointLimitPointAtZero_iff]

/-- Equivalence between Weyl's analytical limit-point condition
`TitchmarshWeyl.IsLimitPointInfty` for $-V_{\alpha,\xi}$ and `IsEndpointLimitPointAtInfty α ξ`. -/
theorem isLimitPointInfty_neg_grushinFiberPotential_iff (α ξ : ℝ) :
    TitchmarshWeyl.IsLimitPointInfty (fun x : ℝ ↦ -grushinFiberPotential α ξ x) ↔
      IsEndpointLimitPointAtInfty α ξ := by
  rw [TitchmarshWeyl.isLimitPointInfty_iff_not_both_memLp_Ioi
      (locallyIntegrableOn_neg_grushinFiberPotential α ξ)
      (isSchrodingerSolOn_grushinFiberSol1 α ξ)
      (isSchrodingerSolOn_grushinFiberSol2 α ξ)
      (scalarWronskian_grushinFiberSol_one_ne_zero α ξ),
    memLp_Ioi_grushinFiberSol1_iff, memLp_Ioi_grushinFiberSol2_iff,
    ← isEndpointLimitCircleAtInfty_iff_memWeightedL2, isEndpointLimitPointAtInfty_iff]

/-- For every $(\alpha, \xi) \in \mathbb{R}^2$, $-V_{\alpha,\xi}$ is in the limit-point case at
$+\infty$. -/
theorem isLimitPointInfty_neg_grushinFiberPotential (α ξ : ℝ) :
    TitchmarshWeyl.IsLimitPointInfty (fun x : ℝ ↦ -grushinFiberPotential α ξ x) :=
  (isLimitPointInfty_neg_grushinFiberPotential_iff α ξ).mpr (isEndpointLimitPointAtInfty α ξ)

private lemma neg_deficiencySubspace_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H) (z : ℂ) :
    (-T).deficiencySubspace z = T.deficiencySubspace (-z) := by
  have hneg_smul : ∀ A : H →ₗ.[ℂ] H, -A = (-1 : ℂ) • A := fun A ↦
    LinearPMap.ext rfl fun _ _ _ ↦ by simp
  have hneg_adjoint : (-T)† = -(T†) := by
    rw [hneg_smul T, LinearPMap.adjoint_smul T (by norm_num : (-1 : ℂ) ≠ 0), map_neg, map_one,
      ← hneg_smul (T†)]
  ext u
  rw [LinearPMap.mem_deficiencySubspace_iff, LinearPMap.mem_deficiencySubspace_iff]
  constructor
  · rintro ⟨hu, hTu⟩
    have hu' : u ∈ T†.domain := by
      have : u ∈ (-(T†)).domain := hneg_adjoint ▸ hu
      simpa only [LinearPMap.neg_domain] using this
    refine ⟨hu', ?_⟩
    have hcongr : (-T)† ⟨u, hu⟩ = (-(T†)) ⟨u, hu'⟩ := by
      have hfn : ∀ A B : H →ₗ.[ℂ] H, A = B → ∀ (ha : u ∈ A.domain) (hb : u ∈ B.domain),
          A ⟨u, ha⟩ = B ⟨u, hb⟩ := by rintro A _ rfl _ _; rfl
      exact hfn _ _ hneg_adjoint hu hu'
    have hval : -(T† ⟨u, hu'⟩) = z • u := by
      simpa only [LinearPMap.neg_apply] using hcongr.symm.trans hTu
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp hval
  · rintro ⟨hu, hTu⟩
    have hu' : u ∈ (-T)†.domain := by
      rw [hneg_adjoint, LinearPMap.neg_domain]
      exact hu
    refine ⟨hu', ?_⟩
    have hcongr : (-T)† ⟨u, hu'⟩ = (-(T†)) ⟨u, hu⟩ := by
      have hfn : ∀ A B : H →ₗ.[ℂ] H, A = B → ∀ (ha : u ∈ A.domain) (hb : u ∈ B.domain),
          A ⟨u, ha⟩ = B ⟨u, hb⟩ := by rintro A _ rfl _ _; rfl
      exact hfn _ _ hneg_adjoint hu' hu
    rw [hcongr, LinearPMap.neg_apply, hTu, neg_smul, neg_neg]

/-- The positive deficiency subspace of `grushinFiberOp α ξ` vanishes iff
`IsBothEndpointsLimitPoint α ξ`. -/
theorem deficiencyPlus_grushinFiberOp_eq_bot_iff (α ξ : ℝ) :
    (grushinFiberOp α ξ).deficiencyPlus = ⊥ ↔ IsBothEndpointsLimitPoint α ξ := by
  rw [grushinFiberOp_def, LinearPMap.deficiencyPlus_def, neg_deficiencySubspace_eq,
    ← LinearPMap.deficiencyMinus_def,
    TitchmarshWeyl.deficiencyMinus_posHalfLineSchrodingerOp_eq_bot_iff,
    isLimitPointZero_neg_grushinFiberPotential_iff,
    isLimitPointInfty_neg_grushinFiberPotential_iff,
    isBothEndpointsLimitPoint_iff]

/-- The negative deficiency subspace of `grushinFiberOp α ξ` vanishes iff
`IsBothEndpointsLimitPoint α ξ`. -/
theorem deficiencyMinus_grushinFiberOp_eq_bot_iff (α ξ : ℝ) :
    (grushinFiberOp α ξ).deficiencyMinus = ⊥ ↔ IsBothEndpointsLimitPoint α ξ := by
  rw [grushinFiberOp_def, LinearPMap.deficiencyMinus_def, neg_deficiencySubspace_eq, neg_neg,
    ← LinearPMap.deficiencyPlus_def,
    TitchmarshWeyl.deficiencyPlus_posHalfLineSchrodingerOp_eq_bot_iff,
    isLimitPointZero_neg_grushinFiberPotential_iff,
    isLimitPointInfty_neg_grushinFiberPotential_iff,
    isBothEndpointsLimitPoint_iff]

/-- Positive deficiency index vanishing criterion for `grushinFiberOp α ξ`. -/
theorem deficiencyIndexPlus_grushinFiberOp_eq_zero_iff (α ξ : ℝ) :
    (grushinFiberOp α ξ).deficiencyIndexPlus = 0 ↔ IsBothEndpointsLimitPoint α ξ := by
  rw [LinearPMap.deficiencyIndexPlus_eq_zero_iff, deficiencyPlus_grushinFiberOp_eq_bot_iff]

/-- Negative deficiency index vanishing criterion for `grushinFiberOp α ξ`. -/
theorem deficiencyIndexMinus_grushinFiberOp_eq_zero_iff (α ξ : ℝ) :
    (grushinFiberOp α ξ).deficiencyIndexMinus = 0 ↔ IsBothEndpointsLimitPoint α ξ := by
  rw [LinearPMap.deficiencyIndexMinus_eq_zero_iff, deficiencyMinus_grushinFiberOp_eq_bot_iff]

/-- **Weyl's criterion for the Grushin fiber operators** (`Quantum_confinement.tex:430, 451`):
$A_\alpha(\xi)$ is essentially self-adjoint on $C_c^\infty(\mathbb{R}^+)$ iff both endpoints
$x = 0$ and $x = \infty$ are in the limit-point case for $V_{\alpha,\xi}$. -/
theorem isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint (α ξ : ℝ) :
    (grushinFiberOp α ξ).IsEssentiallySelfAdjoint ↔ IsBothEndpointsLimitPoint α ξ := by
  rw [grushinFiberOp_def, TitchmarshWeyl.isEssentiallySelfAdjoint_neg_posHalfLineSchrodingerOp_iff,
    isLimitPointZero_neg_grushinFiberPotential_iff,
    isLimitPointInfty_neg_grushinFiberPotential_iff,
    isBothEndpointsLimitPoint_iff]

/-- **Simplified Weyl criterion for the Grushin fiber operators** (`Quantum_confinement.tex:445`):
since $x = \infty$ is always in the limit-point case for $V_{\alpha,\xi}$, $A_\alpha(\xi)$ is
essentially self-adjoint iff $x = 0$ is in the limit-point case (`Quantum_confinement.tex:451`). -/
theorem isEssentiallySelfAdjoint_grushinFiberOp_iff_isEndpointLimitPointAtZero (α ξ : ℝ) :
    (grushinFiberOp α ξ).IsEssentiallySelfAdjoint ↔ IsEndpointLimitPointAtZero α ξ :=
  (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α ξ).trans
    (isBothEndpointsLimitPoint_iff_atZero α ξ)

end Papers.arxiv_2101_04412
