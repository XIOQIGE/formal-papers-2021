module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03057.ComplementedL1
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Papers.arxiv_2108_03057.HaglerStegallTree
import Papers.arxiv_2108_03057.HobbyRiceBisection
import Papers.arxiv_2108_03057.LindenstraussCompactness
import Papers.arxiv_2108_03057.SeparableQuotient
import Papers.arxiv_2108_03057.StepThree

/-!
# Quantitative Hagler–Stegall Theorem and $(1 + \varepsilon)$-Corollary (`arXiv:2108.03057`)

This module assembles the five steps of Chen, Kania, and Ruan (`arXiv:2108.03057`, Section 1,
lines 170–195; Section 3, lines 236–442) to establish the main results of the paper:

- `Papers.arxiv_2108_03057.theoremA_quantified_haglerStegall`: Theorem A (`Thm:B`, lines 170–174),
  proving
  $$\alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X) = \beta_{C([0,1])^*}(X^*)
  = \beta_{L_1([0,1])}(X^*)$$
  for every real Banach space $X$.
- `Papers.arxiv_2108_03057.theoremA_quantified_haglerStegall_separable`: Theorem A (`Thm:B`,
  lines 175–178), proving $\theta_{C(\Delta)}(X) = \beta_{L_1([0,1])}(X^*)$ whenever $X$ is
  separable.
- `Papers.arxiv_2108_03057.corollaryA_almost_isometric_haglerStegall` and
  `Papers.arxiv_2108_03057.corollaryA_almost_isometric_haglerStegall_separable`: Corollary 1.1
  (lines 183–195), the $(1 + \varepsilon)$-isomorphic / $(1 + \varepsilon)$-complemented
  characterizations at value $1$.
- `Papers.arxiv_2108_03057.nonvacuity_corollaryA_CCantor`: joint non-vacuity instantiation on the
  separable Banach space $C(\Delta)$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03057.theoremA_quantified_haglerStegall`: first part of Theorem A (`Thm:B`).
- `Papers.arxiv_2108_03057.theoremA_quantified_haglerStegall_separable`: separable part of
  Theorem A (`Thm:B`).
- `Papers.arxiv_2108_03057.corollaryA_almost_isometric_haglerStegall`: equivalence of (1)–(3) in
  Corollary 1.1.
- `Papers.arxiv_2108_03057.corollaryA_almost_isometric_haglerStegall_separable`: equivalence with
  (4) in Corollary 1.1 for separable $X$.

## Source correspondence

- `main.tex` (Section 1, lines 170–195; Section 3, lines 236–442):
  Theorem A (`Thm:B`) and Corollary 1.1.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetMain : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-- Local normed group instance on `L1UnitInterval`. -/
noncomputable local instance instNormedAddCommGroupL1Main :
    NormedAddCommGroup L1UnitInterval :=
  MeasureTheory.Lp.instNormedAddCommGroup

/-- Local normed space instance on `L1UnitInterval`. -/
noncomputable local instance instNormedSpaceL1Main :
    NormedSpace ℝ L1UnitInterval :=
  MeasureTheory.Lp.instNormedSpace

/-- Local normed group instance on `Ell1EllInftySum`. -/
noncomputable local instance instNormedAddCommGroupEll1SumMain :
    NormedAddCommGroup Ell1EllInftySum :=
  lp.normedAddCommGroup

/-- Local normed space instance on `Ell1EllInftySum`. -/
noncomputable local instance instNormedSpaceEll1SumMain :
    NormedSpace ℝ Ell1EllInftySum :=
  lp.instNormedSpace

/-- Local additive group instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddCommGroupEll1SumMain : AddCommGroup Ell1EllInftySum :=
  instNormedAddCommGroupEll1SumMain.toAddCommGroup

/-- Local additive commutative monoid instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddCommMonoidEll1SumMain : AddCommMonoid Ell1EllInftySum :=
  instNormedAddCommGroupEll1SumMain.toAddCommMonoid

/-- Local additive monoid instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddMonoidEll1SumMain : AddMonoid Ell1EllInftySum :=
  instNormedAddCommGroupEll1SumMain.toAddMonoid

/-- Local module instance on `Ell1EllInftySum`. -/
noncomputable local instance instModuleEll1SumMain : Module ℝ Ell1EllInftySum :=
  instNormedSpaceEll1SumMain.toModule

/-- Local scalar multiplication instance on `Ell1EllInftySum`. -/
noncomputable local instance instSMulEll1SumMain : SMul ℝ Ell1EllInftySum :=
  instModuleEll1SumMain.toSMul

/-! ### Non-triviality of the canonical test Banach spaces -/

section Nontriviality

private lemma nontrivial_ell1EllInftySum : Nontrivial Ell1EllInftySum := by
  let e0 : lp (fun _ : Fin (0 + 1) ↦ ℝ) ⊤ := lp.single ⊤ ⟨0, Nat.zero_lt_succ 0⟩ (1 : ℝ)
  let x0 : Ell1EllInftySum := lp.single 1 0 e0
  have hx0_norm : ‖x0‖ = 1 := by
    dsimp [x0, e0]
    simp [lp.norm_single]
  refine ⟨⟨x0, 0, fun h ↦ ?_⟩⟩
  rw [h, norm_zero] at hx0_norm
  norm_num at hx0_norm

private lemma nontrivial_l1UnitInterval : Nontrivial L1UnitInterval := by
  let f₁ : L1UnitInterval :=
    (memLp_indicator_const' MeasurableSet.univ (1 : ℝ)).toLp (Set.univ.indicator fun _ ↦ (1 : ℝ))
  have hnorm : ‖f₁‖ = 1 := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_congr_ae
          (memLp_indicator_const' MeasurableSet.univ (1 : ℝ)).coeFn_toLp,
      MeasureTheory.eLpNorm_one_eq_lintegral_eNorm
        (memLp_indicator_const' MeasurableSet.univ (1 : ℝ)).aestronglyMeasurable]
    have hfun : (fun t : ℝ ↦ ‖(Set.univ.indicator (fun _ : ℝ ↦ (1 : ℝ))) t‖ₑ) =
        Set.univ.indicator (1 : ℝ → ℝ≥0∞) := by
      ext t; simp
    rw [hfun, MeasureTheory.lintegral_indicator_one MeasurableSet.univ,
      unitIntervalMeasure_univ, ENNReal.toReal_one]
  refine ⟨⟨f₁, 0, fun h ↦ ?_⟩⟩
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

private lemma nontrivial_cCantor : Nontrivial C(cantorSet, ℝ) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hpt : (1 : C(cantorSet, ℝ)) ⟨0, zero_mem_cantorSet⟩ =
      (0 : C(cantorSet, ℝ)) ⟨0, zero_mem_cantorSet⟩ :=
    DFunLike.congr_fun h ⟨0, zero_mem_cantorSet⟩
  simp at hpt

private lemma nontrivial_cUnitIntervalDual : Nontrivial (StrongDual ℝ C(unitInterval, ℝ)) := by
  let δ₀ : StrongDual ℝ C(unitInterval, ℝ) :=
    { toLinearMap :=
        { toFun := fun f ↦ f 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_eval_const 0 }
  refine ⟨⟨δ₀, 0, fun h ↦ ?_⟩⟩
  have h1 : δ₀ 1 = (0 : StrongDual ℝ C(unitInterval, ℝ)) 1 := DFunLike.congr_fun h 1
  simp [δ₀] at h1

end Nontriviality

/-! ### Theorem A (`Thm:B`) and Corollary 1.1 -/

section MainResults

/-- **Theorem A (`main.tex`, lines 170–174)**: for every real Banach space $X$,
$$\alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X) = \beta_{C([0,1])^*}(X^*)
= \beta_{L_1([0,1])}(X^*).$$ -/
theorem theoremA_quantified_haglerStegall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    alpha Ell1EllInftySum X = beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) ∧
      beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) =
        beta L1UnitInterval (StrongDual ℝ X) := by
  have h1 : beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) ≤ alpha Ell1EllInftySum X :=
    step1_beta_CUnitInterval_dual_le_alpha X
  have h2 : beta L1UnitInterval (StrongDual ℝ X) ≤
      beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) :=
    beta_L1_le_beta_CUnitInterval_dual X
  have h3 : alpha Ell1EllInftySum X ≤ beta L1UnitInterval (StrongDual ℝ X) :=
    step3_alpha_ell1_le_beta_L1 X
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm (h1.trans h3) h2⟩

/-- **Theorem A, separable part (`main.tex`, lines 175–178)**: for every separable real normed
space $X$,
$$\theta_{C(\Delta)}(X) = \beta_{L_1([0,1])}(X^*).$$ -/
theorem theoremA_quantified_haglerStegall_separable (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] :
    theta C(cantorSet, ℝ) X = beta L1UnitInterval (StrongDual ℝ X) :=
  le_antisymm (step5_theta_CCantor_le_beta_L1 X) (beta_L1_le_theta_CCantor X)

/-- **Corollary A (`main.tex`, lines 183–190)**: for every real Banach space $X$, the following
three assertions are equivalent:
1. $X$ contains almost isometric copies of $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$;
2. for every $\varepsilon > 0$, $X^*$ contains a $(1 + \varepsilon)$-complemented closed subspace
   that is $(1 + \varepsilon)$-isomorphic to $L_1([0,1])$;
3. for every $\varepsilon > 0$, $X^*$ contains a $(1 + \varepsilon)$-complemented closed subspace
   that is $(1 + \varepsilon)$-isomorphic to $C([0,1])^*$. -/
theorem corollaryA_almost_isometric_haglerStegall (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    ((∀ ε : ℝ, 0 < ε →
        ∃ (Z : Submodule ℝ X), IsClosed (Z : Set X) ∧ Nonempty (Ell1EllInftySum ≃L[ℝ] Z) ∧
          TauCeti.banachMazurDist ℝ Ell1EllInftySum Z ≤ 1 + ε) ↔
      (∀ ε : ℝ, 0 < ε →
        ∃ (M : Submodule ℝ (StrongDual ℝ X)), IsClosed (M : Set (StrongDual ℝ X)) ∧
          Nonempty (L1UnitInterval ≃L[ℝ] M) ∧
          TauCeti.banachMazurDist ℝ L1UnitInterval M ≤ 1 + ε ∧
          ∃ P : StrongDual ℝ X →L[ℝ] M, (∀ m : M, P m = m) ∧ ‖P‖ ≤ 1 + ε)) ∧
    ((∀ ε : ℝ, 0 < ε →
        ∃ (M : Submodule ℝ (StrongDual ℝ X)), IsClosed (M : Set (StrongDual ℝ X)) ∧
          Nonempty (L1UnitInterval ≃L[ℝ] M) ∧
          TauCeti.banachMazurDist ℝ L1UnitInterval M ≤ 1 + ε ∧
          ∃ P : StrongDual ℝ X →L[ℝ] M, (∀ m : M, P m = m) ∧ ‖P‖ ≤ 1 + ε) ↔
      (∀ ε : ℝ, 0 < ε →
        ∃ (M : Submodule ℝ (StrongDual ℝ X)), IsClosed (M : Set (StrongDual ℝ X)) ∧
          Nonempty (StrongDual ℝ C(unitInterval, ℝ) ≃L[ℝ] M) ∧
          TauCeti.banachMazurDist ℝ (StrongDual ℝ C(unitInterval, ℝ)) M ≤ 1 + ε ∧
          ∃ P : StrongDual ℝ X →L[ℝ] M, (∀ m : M, P m = m) ∧ ‖P‖ ≤ 1 + ε)) := by
  have : Nontrivial Ell1EllInftySum := nontrivial_ell1EllInftySum
  have : Nontrivial L1UnitInterval := nontrivial_l1UnitInterval
  have : Nontrivial (StrongDual ℝ C(unitInterval, ℝ)) := nontrivial_cUnitIntervalDual
  obtain ⟨hαβ, hββ⟩ := theoremA_quantified_haglerStegall X
  have h12 : alpha Ell1EllInftySum X = beta L1UnitInterval (StrongDual ℝ X) := hαβ.trans hββ
  rw [← alpha_eq_one_iff, ← beta_eq_one_iff, ← beta_eq_one_iff]
  exact ⟨by rw [h12], by rw [hββ]⟩

/-- **Corollary A, separable assertion (`main.tex`, lines 191–195)**: when $X$ is a separable real
Banach space, assertion (1) (and hence (2) and (3)) is equivalent to:
4. for every $\varepsilon > 0$, there exists a $(1 + \varepsilon)$-quotient map
   $T : X \toL[\mathbb{R}] C(\Delta)$ such that $T^*[C(\Delta)^*]$ is
   $(1 + \varepsilon)$-complemented in $X^*$. -/
theorem corollaryA_almost_isometric_haglerStegall_separable (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] :
    (∀ ε : ℝ, 0 < ε →
        ∃ (Z : Submodule ℝ X), IsClosed (Z : Set X) ∧ Nonempty (Ell1EllInftySum ≃L[ℝ] Z) ∧
          TauCeti.banachMazurDist ℝ Ell1EllInftySum Z ≤ 1 + ε) ↔
      (∀ ε : ℝ, 0 < ε →
        ∃ T : X →L[ℝ] C(cantorSet, ℝ), IsLambdaQuotientMap (1 + ε) T ∧
          ∃ P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X,
            LinearMap.range P.toLinearMap =
              LinearMap.range (ContinuousLinearMap.precomp ℝ T).toLinearMap ∧
            P.comp P = P ∧ ‖P‖ ≤ 1 + ε) := by
  have : Nontrivial Ell1EllInftySum := nontrivial_ell1EllInftySum
  have : Nontrivial C(cantorSet, ℝ) := nontrivial_cCantor
  obtain ⟨hαβ, hββ⟩ := theoremA_quantified_haglerStegall X
  have hθ := theoremA_quantified_haglerStegall_separable X
  have h14 : alpha Ell1EllInftySum X = theta C(cantorSet, ℝ) X :=
    (hαβ.trans hββ).trans hθ.symm
  rw [← alpha_eq_one_iff, ← theta_eq_one_iff, h14]

end MainResults

/-! ### Non-vacuity check on $C(\Delta)$ -/

section NonVacuity

/-- For $X = C(\Delta)$, $\theta_{C(\Delta)}(C(\Delta)) = 1$ via the identity operator. -/
theorem theta_CCantor_self_eq_one :
    theta C(cantorSet, ℝ) C(cantorSet, ℝ) = 1 := by
  have : Nontrivial C(cantorSet, ℝ) := nontrivial_cCantor
  refine le_antisymm ?_ one_le_theta
  have hle := theta_le_of_factor (ContinuousLinearMap.id ℝ C(cantorSet, ℝ))
    (ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ)))
    (by ext φ f; rfl)
  have hid : ‖ContinuousLinearMap.id ℝ C(cantorSet, ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hids : ‖ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hprod : ‖ContinuousLinearMap.id ℝ C(cantorSet, ℝ)‖ *
      ‖ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ))‖ ≤ 1 :=
    (mul_le_mul hid hids (norm_nonneg _) zero_le_one).trans (by norm_num)
  exact hle.trans ((ENNReal.ofReal_le_ofReal hprod).trans (by simp))

/-- Joint non-vacuity sanity check: on the separable Banach space $X = C(\Delta)$, all four
invariants $\alpha_{(\bigoplus \ell_\infty^n)_{\ell_1}}$, $\beta_{C([0,1])^*}$,
$\beta_{L_1([0,1])}$, and $\theta_{C(\Delta)}$ take the finite value `1`, and all four
$(1 + \varepsilon)$-conditions of Corollary A hold simultaneously. -/
theorem nonvacuity_corollaryA_CCantor :
    alpha Ell1EllInftySum C(cantorSet, ℝ) = 1 ∧
      beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ C(cantorSet, ℝ)) = 1 ∧
      beta L1UnitInterval (StrongDual ℝ C(cantorSet, ℝ)) = 1 ∧
      theta C(cantorSet, ℝ) C(cantorSet, ℝ) = 1 := by
  have hsep : TopologicalSpace.SeparableSpace C(cantorSet, ℝ) := inferInstance
  obtain ⟨h1, h2⟩ := theoremA_quantified_haglerStegall C(cantorSet, ℝ)
  have h3 := theoremA_quantified_haglerStegall_separable C(cantorSet, ℝ)
  have h4 := theta_CCantor_self_eq_one
  refine ⟨?_, ?_, ?_, h4⟩
  · rw [h1, h2, ← h3, h4]
  · rw [h2, ← h3, h4]
  · rw [← h3, h4]

end NonVacuity

end Papers.arxiv_2108_03057
