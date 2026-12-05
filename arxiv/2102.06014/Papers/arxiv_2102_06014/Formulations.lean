module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagi Buchatsky and Eran Treister, "Full
   waveform inversion using extended and simultaneous sources", arXiv:2102.06014 (v2),
   https://arxiv.org/abs/2102.06014. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06014.Helmholtz

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# FWI Optimization Formulations, PDE Elimination, Penalty Relaxation, and Split Data Minimization

Formalizes the Full Waveform Inversion (FWI) optimization formulations
(``) of Sagi Buchatsky and Eran Treister, *Full waveform inversion using
extended and simultaneous sources* (`arXiv:2102.06014v2`):
1. Constrained FWI (``): `isBoxFeasible`, `isPDEFeasible`, `phiConstrained`.
2. Reduced FWI (``): `phiReduced`, exact PDE elimination and global
   optimality equivalence (`phiConstrained_isMin_iff_phiReduced_isMin`), Fréchet derivative, and
   Armijo Gauss–Newton descent.
3. Penalized FWI (``): `pdeResidualSq`, `phiPenalized`, monotonicity in `β`,
   relaxation bounds (`phiPenalized_min_le_phiReduced_min`), and `pdeResidualSq_le_div_beta`.
4. Extended-source FWI (``): `phiExtSrc`, `phiExtSrc_mono_beta`,
   `phiExtSrc_at_q_eq_phiReduced`, and offset bridge `phiReduced_eq_phiExtSrc_offset`.
5. Split simultaneous-sources (``, ``):
   `phiReducedSplit`, `phiReducedSplit_at_predicted_eq`, column-stack form, closed-form data
   solution (`splitDataMatrix`, `splitDataRHS`, `splitDataOpt`), completion-of-squares identity,
   and unique minimizer `iff` (`isMin_phiReducedSplit_dHat_iff`).
6. Concrete `Fin 2` positive and negative witnesses.

## Main declarations

* `Papers.arxiv_2102_06014.isBoxFeasible`, `Papers.arxiv_2102_06014.isPDEFeasible`,
  `Papers.arxiv_2102_06014.phiConstrained`, `Papers.arxiv_2102_06014.phiReduced`,
  `Papers.arxiv_2102_06014.phiConstrained_eq_phiReduced_of_isPDEFeasible`,
  `Papers.arxiv_2102_06014.phiConstrained_isMin_iff_phiReduced_isMin`,
  `Papers.arxiv_2102_06014.hasFDerivAt_phiReduced`,
  `Papers.arxiv_2102_06014.exists_armijo_phiReduced`,
  `Papers.arxiv_2102_06014.pdeResidualSq`, `Papers.arxiv_2102_06014.phiPenalized`,
  `Papers.arxiv_2102_06014.phiPenalized_min_le_phiReduced_min`,
  `Papers.arxiv_2102_06014.pdeResidualSq_le_div_beta`,
  `Papers.arxiv_2102_06014.phiExtSrc`,
  `Papers.arxiv_2102_06014.phiExtSrc_at_q_eq_phiReduced`,
  `Papers.arxiv_2102_06014.phiReduced_eq_phiExtSrc_offset`,
  `Papers.arxiv_2102_06014.phiReducedSplit`,
  `Papers.arxiv_2102_06014.phiReducedSplit_at_predicted_eq`,
  `Papers.arxiv_2102_06014.sum_splitDataResidual_eq_weightedMatNormSq`,
  `Papers.arxiv_2102_06014.splitDataMatrix`, `Papers.arxiv_2102_06014.splitDataRHS`,
  `Papers.arxiv_2102_06014.splitDataOpt`,
  `Papers.arxiv_2102_06014.phiReducedSplit_sub_splitDataOpt_eq_sum`,
  `Papers.arxiv_2102_06014.isMin_phiReducedSplit_dHat_iff`,
  `Papers.arxiv_2102_06014.formulations_elimination_and_relaxation_witness_fin_two`,
  `Papers.arxiv_2102_06014.phiExtSrc_and_splitDataOpt_witness_fin_two`.

## Source correspondence (`main.tex`, ``)

* `` (L176–184): `isBoxFeasible`, `isPDEFeasible`, `phiConstrained`.
* `` (L211–220): `phiReduced`,
  `phiConstrained_eq_phiReduced_of_isPDEFeasible`, `phiConstrained_isMin_iff_phiReduced_isMin`,
  `hasFDerivAt_phiReduced`, `exists_armijo_phiReduced`.
* `` (L222–227): `pdeResidualSq`, `phiPenalized`, `phiPenalized_zero_beta`,
  `phiPenalized_eq_phiConstrained_of_isPDEFeasible`, `phiPenalized_eq_phiReduced_of_fwiState`,
  `phiConstrained_le_phiPenalized`, `phiPenalized_mono_beta`, `exists_u_phiPenalized_le_phiReduced`,
  `phiPenalized_min_le_phiReduced_min`, `pdeResidualSq_le_div_beta`.
* `` (L230–237): `phiExtSrc`, `phiExtSrc_eq_fwiMisfit_add`,
  `phiExtSrc_mono_beta`, `phiExtSrc_at_q_eq_phiReduced`, `phiReduced_eq_phiExtSrc_offset`.
* ``, `` (L248–261): `phiReducedSplit`,
  `phiReducedSplit_at_predicted_eq`, `sum_splitDataResidual_eq_weightedMatNormSq`,
  `splitDataMatrix`, `splitDataRHS`, `splitDataOpt`, `phiReducedSplit_sub_splitDataOpt_eq_sum`,
  `isMin_phiReducedSplit_dHat_iff`.

## Formalization notes

* Line 243 (``) omits exponent `2` on `\|A x_i\|_2` (formalized in
  `SimultaneousSources.lean`). ``–`` and the first equality
  of `` hold verbatim under explicit Hermitian / positive-(semi)definite
  and invertibility hypotheses.
* `exists_armijo_phiReduced` passes through to `exists_armijo_fwi_gaussNewton` in
  `Helmholtz.lean`, using `fwiGaussNewtonHessian` with factor `2` on the misfit sum matching
  `fwiMisfit` (see `Helmholtz.lean` `## Formalization notes`).
-/

public section
namespace Papers.arxiv_2102_06014
noncomputable section
open scoped ComplexOrder Matrix

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### 1. Box & PDE Feasibility and Constrained FWI Formulation (``) -/

section Constrained
variable {N M S F : Type*}

/-- Model bound-constraint predicate `mL ≤ m ≤ mH` (`m ∈ Set.Icc mL mH`). -/
def isBoxFeasible (mL mH m : N → ℝ) : Prop := m ∈ Set.Icc mL mH
theorem isBoxFeasible_def (mL mH m : N → ℝ) :
    isBoxFeasible mL mH m = (m ∈ Set.Icc mL mH) := by rfl
@[grind =] theorem isBoxFeasible_iff (mL mH m : N → ℝ) :
    isBoxFeasible mL mH m ↔ mL ≤ m ∧ m ≤ mH := Set.mem_Icc
/-- Pointwise characterization of box feasibility `∀ i, mL i ≤ m i ∧ m i ≤ mH i`. -/
theorem isBoxFeasible_iff_forall (mL mH m : N → ℝ) :
    isBoxFeasible mL mH m ↔ ∀ i, mL i ≤ m i ∧ m i ≤ mH i := by
  simp only [isBoxFeasible_iff, Pi.le_def, forall_and]
/-- The lower bound `mL` is box-feasible whenever `mL ≤ mH`. -/
theorem isBoxFeasible_self_left {mL mH : N → ℝ} (h : mL ≤ mH) : isBoxFeasible mL mH mL :=
  Set.left_mem_Icc.mpr h
/-- The upper bound `mH` is box-feasible whenever `mL ≤ mH`. -/
theorem isBoxFeasible_self_right {mL mH : N → ℝ} (h : mL ≤ mH) : isBoxFeasible mL mH mH :=
  Set.right_mem_Icc.mpr h
/-- Box-feasible models exist iff `mL ≤ mH`. -/
theorem exists_isBoxFeasible_iff (mL mH : N → ℝ) : (∃ m, isBoxFeasible mL mH m) ↔ mL ≤ mH :=
  Set.nonempty_Icc

section PDEFeas
variable [Fintype N] [DecidableEq N]
/-- Forward Helmholtz PDE feasibility `∀ s j, helmholtzOp L (ω j) m *ᵥ u s j = q s`. -/
def isPDEFeasible (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ) (m : N → ℝ)
    (u : S → F → N → ℂ) : Prop := ∀ s j, helmholtzOp L (ω j) m *ᵥ u s j = q s
theorem isPDEFeasible_def (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ) (m : N → ℝ)
    (u : S → F → N → ℂ) : isPDEFeasible L ω q m u =
      (∀ s j, helmholtzOp L (ω j) m *ᵥ u s j = q s) := by rfl
@[grind =] theorem isPDEFeasible_iff (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) :
    isPDEFeasible L ω q m u ↔ ∀ s j, helmholtzOp L (ω j) m *ᵥ u s j = q s := Iff.rfl
/-- Under frequency-wise invertibility, `fwiState` is PDE-feasible. -/
theorem isPDEFeasible_fwiState (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ) (m : N → ℝ)
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) :
    isPDEFeasible L ω q m (fun s j ↦ fwiState L (ω j) m (q s)) :=
  fun s j ↦ helmholtzOp_mulVec_fwiState (q s) (hunit j)
/-- Under frequency-wise invertibility, PDE feasibility uniquely identifies `u` with `fwiState`. -/
theorem isPDEFeasible_iff_eq_fwiState (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) :
    isPDEFeasible L ω q m u ↔ u = fun s j ↦ fwiState L (ω j) m (q s) :=
  ⟨fun h ↦ funext fun s ↦ funext fun j ↦ fwiState_eq_of_helmholtzOp_mulVec (hunit j) (h s j),
    fun hu ↦ hu ▸ isPDEFeasible_fwiState L ω q m hunit⟩
/-- Pointwise extraction of `u s j = fwiState L (ω j) m (q s)` from `isPDEFeasible`. -/
theorem isPDEFeasible.eq_fwiState {L : Matrix N N ℂ} {ω : F → ℝ} {q : S → N → ℂ} {m : N → ℝ}
    {u : S → F → N → ℂ} (hpde : isPDEFeasible L ω q m u)
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) (s : S) (j : F) :
    u s j = fwiState L (ω j) m (q s) := fwiState_eq_of_helmholtzOp_mulVec (hunit j) (hpde s j)
end PDEFeas

section PhiConstr
variable [Fintype N] [Fintype M] [Fintype S] [Fintype F]
/-- All-at-once PDE-constrained FWI objective ``. -/
def phiConstrained (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (dObs : S → F → M → ℂ) (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) : ℝ :=
  (∑ j : F, ∑ s : S,
    weightedVecNormSq (W s j) ((ofRealMat (P s))ᵀ *ᵥ u s j - dObs s j)) + α * R m
theorem phiConstrained_def (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (dObs : S → F → M → ℂ) (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) :
    phiConstrained P W dObs α R m u = (∑ j : F, ∑ s : S,
      weightedVecNormSq (W s j) ((ofRealMat (P s))ᵀ *ᵥ u s j - dObs s j)) + α * R m := by rfl
/-- Nonnegativity of `phiConstrained` under PSD weights `W s j`, `0 ≤ α`, and `0 ≤ R m`. -/
theorem phiConstrained_nonneg (P : S → Matrix N M ℝ) {W : S → F → Matrix M M ℂ}
    (hW : ∀ s j, (W s j).PosSemidef) (dObs : S → F → M → ℂ) {α : ℝ} (hα : 0 ≤ α)
    {R : (N → ℝ) → ℝ} {m : N → ℝ} (hR : 0 ≤ R m) (u : S → F → N → ℂ) :
    0 ≤ phiConstrained P W dObs α R m u :=
  add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦
    weightedVecNormSq_nonneg (hW s j) _) (mul_nonneg hα hR)
end PhiConstr
end Constrained

/-! ### 2. Reduced Formulation, PDE Elimination, and Armijo Descent (``) -/

section Reduced
variable {N M S F : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype S] [Fintype F]

/-- Reduced PDE-eliminated FWI objective ``. -/
def phiReduced (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) : ℝ :=
  fwiMisfit L ω P W q 0 dObs m + α * R m
theorem phiReduced_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiReduced L ω P W q dObs α R m = fwiMisfit L ω P W q 0 dObs m + α * R m := by rfl
/-- Explicit double-sum expansion of `phiReduced` in terms of `fwiState`. -/
theorem phiReduced_eq_sum (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiReduced L ω P W q dObs α R m = (∑ j : F, ∑ s : S, weightedVecNormSq (W s j)
      ((ofRealMat (P s))ᵀ *ᵥ fwiState L (ω j) m (q s) - dObs s j)) + α * R m := by
  rw [phiReduced_def, fwiMisfit_def]; simp_rw [fwiMisfitTerm_def, Pi.zero_apply, add_zero]
/-- Nonnegativity of `phiReduced` under PSD weights `W s j`, `0 ≤ α`, and `0 ≤ R m`. -/
theorem phiReduced_nonneg (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) {α : ℝ} (hα : 0 ≤ α) {R : (N → ℝ) → ℝ} {m : N → ℝ}
    (hR : 0 ≤ R m) : 0 ≤ phiReduced L ω P W q dObs α R m :=
  phiReduced_eq_sum L ω P W q dObs α R m ▸ add_nonneg (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg (hW s j) _) (mul_nonneg hα hR)
/-- Evaluating `phiConstrained` at `fwiState` coincides with `phiReduced`. -/
theorem phiConstrained_fwiState_eq_phiReduced (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiConstrained P W dObs α R m (fun s j ↦ fwiState L (ω j) m (q s)) =
      phiReduced L ω P W q dObs α R m := by rw [phiConstrained_def, phiReduced_eq_sum]
/-- Exact value equivalence between `phiConstrained` and `phiReduced` on any PDE-feasible
wavefield `u` under frequency-wise Helmholtz invertibility. -/
theorem phiConstrained_eq_phiReduced_of_isPDEFeasible (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) {m : N → ℝ} {u : S → F → N → ℂ}
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) (hpde : isPDEFeasible L ω q m u) :
    phiConstrained P W dObs α R m u = phiReduced L ω P W q dObs α R m := by
  rw [(isPDEFeasible_iff_eq_fwiState L ω q m u hunit).mp hpde]
  exact phiConstrained_fwiState_eq_phiReduced L ω P W q dObs α R m

/-- Exact constrained-to-reduced global-optimality equivalence over box- and PDE-feasible pairs
`(m, u)` when `helmholtzOp` is invertible on the entire box `[mL, mH]`. -/
theorem phiConstrained_isMin_iff_phiReduced_isMin (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) (mL mH : N → ℝ)
    (hunit : ∀ m' j, isBoxFeasible mL mH m' → IsUnit (helmholtzOp L (ω j) m'))
    {m : N → ℝ} {u : S → F → N → ℂ}
    (hm : isBoxFeasible mL mH m) (hu : isPDEFeasible L ω q m u) :
    IsMinOn (fun p : (N → ℝ) × (S → F → N → ℂ) ↦ phiConstrained P W dObs α R p.1 p.2)
        {p | isBoxFeasible mL mH p.1 ∧ isPDEFeasible L ω q p.1 p.2} (m, u) ↔
      IsMinOn (phiReduced L ω P W q dObs α R) {m' | isBoxFeasible mL mH m'} m := by
  have hcur := phiConstrained_eq_phiReduced_of_isPDEFeasible L ω P W q dObs α R (hunit m · hm) hu
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin m' hm' ↦ ?_, fun hmin p hp ↦ ?_⟩
  · have hu' := isPDEFeasible_fwiState L ω q m' (hunit m' · hm')
    have hle := hmin (m', fun s j ↦ fwiState L (ω j) m' (q s)) ⟨hm', hu'⟩
    dsimp only at hle; rwa [hcur, phiConstrained_fwiState_eq_phiReduced] at hle
  · have hp_eq := phiConstrained_eq_phiReduced_of_isPDEFeasible L ω P W q dObs α R
      (hunit p.1 · hp.1) hp.2
    dsimp only; rw [hcur, hp_eq]; exact hmin p.1 hp.1

/-- Existence-of-minimizer equivalence between constrained `` and reduced
`` over `[mL, mH]`. -/
theorem exists_isMinOn_phiConstrained_iff_exists_isMinOn_phiReduced (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) (mL mH : N → ℝ)
    (hunit : ∀ m' j, isBoxFeasible mL mH m' → IsUnit (helmholtzOp L (ω j) m')) :
    (∃ m u, isBoxFeasible mL mH m ∧ isPDEFeasible L ω q m u ∧
        IsMinOn (fun p : (N → ℝ) × (S → F → N → ℂ) ↦ phiConstrained P W dObs α R p.1 p.2)
          {p | isBoxFeasible mL mH p.1 ∧ isPDEFeasible L ω q p.1 p.2} (m, u)) ↔
      (∃ m, isBoxFeasible mL mH m ∧
        IsMinOn (phiReduced L ω P W q dObs α R) {m' | isBoxFeasible mL mH m'} m) := by
  refine ⟨fun ⟨m, u, hm, hu, hmin⟩ ↦ ⟨m, hm, (phiConstrained_isMin_iff_phiReduced_isMin L ω P W q
      dObs α R mL mH hunit hm hu).mp hmin⟩, fun ⟨m, hm, hmin⟩ ↦ ?_⟩
  have hu := isPDEFeasible_fwiState L ω q m (hunit m · hm)
  exact ⟨m, fun s j ↦ fwiState L (ω j) m (q s), hm, hu,
    (phiConstrained_isMin_iff_phiReduced_isMin L ω P W q dObs α R mL mH hunit hm hu).mpr hmin⟩

/-- Exact Fréchet derivative of `phiReduced` via `hasFDerivAt_fwiMisfit` at `z = 0`. -/
theorem hasFDerivAt_phiReduced (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).IsHermitian) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) (α : ℝ) {R : (N → ℝ) → ℝ} {gR m : N → ℝ}
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) (hR : HasFDerivAt R (dotProductCLM gR) m) :
    HasFDerivAt (phiReduced L ω P W q dObs α R)
      (dotProductCLM (fwiMisfitGrad L ω P W q 0 dObs m + α • gR)) m := by
  rw [show phiReduced L ω P W q dObs α R = fun m' ↦ fwiMisfit L ω P W q 0 dObs m' + α * R m' from
      funext fun _ ↦ phiReduced_def _ _ _ _ _ _ _ _ _, dotProductCLM_add, dotProductCLM_smul]
  exact (hasFDerivAt_fwiMisfit L ω P hW q 0 dObs hunit).add (hR.const_mul α)

/-- Armijo sufficient decrease and strict objective decrease for a Gauss–Newton step on
`phiReduced` (`z = 0`). -/
theorem exists_armijo_phiReduced (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) {α : ℝ} (hα : 0 < α) {HR : Matrix N N ℝ} (hHR : HR.PosDef)
    {R : (N → ℝ) → ℝ} {gR δm m : N → ℝ} {c₁ : ℝ}
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) (hR : HasFDerivAt R (dotProductCLM gR) m)
    (hgradNe : fwiMisfitGrad L ω P W q 0 dObs m + α • gR ≠ 0)
    (hsol : fwiGaussNewtonHessian L ω P W q 0 α HR m *ᵥ δm =
      -(fwiMisfitGrad L ω P W q 0 dObs m + α • gR)) (hc₁ : c₁ ∈ Set.Ioo 0 1) :
    ∃ μ > 0, Optimization.SatisfiesArmijo
        (fun t ↦ phiReduced L ω P W q dObs α R (m + t • δm)) c₁ μ ∧
      phiReduced L ω P W q dObs α R (m + μ • δm) < phiReduced L ω P W q dObs α R m := by
  simpa only [phiReduced_def] using
    exists_armijo_fwi_gaussNewton L ω P hW q 0 dObs hα hHR hunit hR hgradNe hsol hc₁
end Reduced

/-! ### 3. Penalized Formulation and Relaxation Bounds (``) -/

section Penalized
variable {N M S F : Type*} [Fintype N] [DecidableEq N] [Fintype S] [Fintype F]

/-- Sum of squared `ℓ₂` PDE residuals `∑ j, ∑ s, ‖H(m, ω j) u s j - q s‖₂²`. -/
def pdeResidualSq (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) : ℝ :=
  ∑ j : F, ∑ s : S, weightedVecNormSq (1 : Matrix N N ℂ) (helmholtzOp L (ω j) m *ᵥ u s j - q s)
theorem pdeResidualSq_def (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) : pdeResidualSq L ω q m u = ∑ j : F, ∑ s : S,
      weightedVecNormSq (1 : Matrix N N ℂ) (helmholtzOp L (ω j) m *ᵥ u s j - q s) := by rfl
/-- Coordinatewise `‖·‖²` expansion of `pdeResidualSq`. -/
theorem pdeResidualSq_eq_sum_norm_sq (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) : pdeResidualSq L ω q m u =
      ∑ j : F, ∑ s : S, ∑ i : N, ‖(helmholtzOp L (ω j) m *ᵥ u s j - q s) i‖ ^ 2 := by
  rw [pdeResidualSq_def]; simp_rw [weightedVecNormSq_one]
/-- Nonnegativity of `pdeResidualSq`. -/
theorem pdeResidualSq_nonneg (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) : 0 ≤ pdeResidualSq L ω q m u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    weightedVecNormSq_nonneg Matrix.PosSemidef.one _
/-- `pdeResidualSq` vanishes iff `(m, u)` is PDE-feasible. -/
theorem pdeResidualSq_eq_zero_iff_isPDEFeasible (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (u : S → F → N → ℂ) : pdeResidualSq L ω q m u = 0 ↔ isPDEFeasible L ω q m u := by
  rw [pdeResidualSq_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦
      weightedVecNormSq_nonneg Matrix.PosSemidef.one _, isPDEFeasible_iff]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      weightedVecNormSq_nonneg Matrix.PosSemidef.one _,
    weightedVecNormSq_eq_zero_iff Matrix.PosDef.one, sub_eq_zero, Finset.mem_univ, forall_true_left]
  exact forall_comm
/-- Under frequency-wise invertibility, `pdeResidualSq` vanishes at `fwiState`. -/
theorem pdeResidualSq_fwiState (L : Matrix N N ℂ) (ω : F → ℝ) (q : S → N → ℂ)
    (m : N → ℝ) (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) :
    pdeResidualSq L ω q m (fun s j ↦ fwiState L (ω j) m (q s)) = 0 :=
  (pdeResidualSq_eq_zero_iff_isPDEFeasible L ω q m _).mpr (isPDEFeasible_fwiState L ω q m hunit)

variable [Fintype M]

/-- Penalty-relaxed FWI objective ``. -/
def phiPenalized (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) : ℝ :=
  phiConstrained P W dObs α R m u + β * pdeResidualSq L ω q m u
theorem phiPenalized_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) :
    phiPenalized L ω P W q dObs β α R m u =
      phiConstrained P W dObs α R m u + β * pdeResidualSq L ω q m u := by rfl
/-- Nonnegativity of `phiPenalized` under PSD weights `W s j`, `0 ≤ β`, `0 ≤ α`, and `0 ≤ R m`. -/
theorem phiPenalized_nonneg (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) {R : (N → ℝ) → ℝ}
    {m : N → ℝ} (hR : 0 ≤ R m) (u : S → F → N → ℂ) :
    0 ≤ phiPenalized L ω P W q dObs β α R m u :=
  add_nonneg (phiConstrained_nonneg P hW dObs hα hR u)
    (mul_nonneg hβ (pdeResidualSq_nonneg L ω q m u))
/-- Zero penalty parameter `β = 0` reduces `phiPenalized` to `phiConstrained`. -/
@[simp, grind =] theorem phiPenalized_zero_beta (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) :
    phiPenalized L ω P W q dObs 0 α R m u = phiConstrained P W dObs α R m u := by
  simp [phiPenalized_def]
/-- On any PDE-feasible wavefield `u`, `phiPenalized` equals `phiConstrained` for all `β`. -/
theorem phiPenalized_eq_phiConstrained_of_isPDEFeasible (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) {m : N → ℝ} {u : S → F → N → ℂ}
    (hpde : isPDEFeasible L ω q m u) :
    phiPenalized L ω P W q dObs β α R m u = phiConstrained P W dObs α R m u := by
  rw [phiPenalized_def, (pdeResidualSq_eq_zero_iff_isPDEFeasible L ω q m u).mpr hpde,
    mul_zero, add_zero]
/-- Under invertibility, evaluating `phiPenalized` at `fwiState` equals `phiReduced`. -/
theorem phiPenalized_eq_phiReduced_of_fwiState (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) {m : N → ℝ} (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) :
    phiPenalized L ω P W q dObs β α R m (fun s j ↦ fwiState L (ω j) m (q s)) =
      phiReduced L ω P W q dObs α R m := by
  rw [phiPenalized_eq_phiConstrained_of_isPDEFeasible L ω P W q dObs β α R
    (isPDEFeasible_fwiState L ω q m hunit), phiConstrained_fwiState_eq_phiReduced]
/-- For `0 ≤ β`, `phiConstrained ≤ phiPenalized`. -/
theorem phiConstrained_le_phiPenalized (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) :
    phiConstrained P W dObs α R m u ≤ phiPenalized L ω P W q dObs β α R m u := by
  rw [phiPenalized_def]
  exact le_add_of_nonneg_right (mul_nonneg hβ (pdeResidualSq_nonneg L ω q m u))
/-- Monotonicity of `phiPenalized` with respect to the penalty parameter `β`. -/
theorem phiPenalized_mono_beta (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ) {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (u : S → F → N → ℂ) :
    phiPenalized L ω P W q dObs β₁ α R m u ≤ phiPenalized L ω P W q dObs β₂ α R m u :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ (pdeResidualSq_nonneg L ω q m u))
/-- Pointwise relaxation: at any model `m` with invertible Helmholtz operators, there exists `u`
(specifically `fwiState`) with `phiPenalized ... m u ≤ phiReduced ... m`. -/
theorem exists_u_phiPenalized_le_phiReduced (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) {m : N → ℝ} (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) :
    ∃ u, phiPenalized L ω P W q dObs β α R m u ≤ phiReduced L ω P W q dObs α R m :=
  ⟨fun s j ↦ fwiState L (ω j) m (q s),
    (phiPenalized_eq_phiReduced_of_fwiState L ω P W q dObs β α R hunit).le⟩
/-- Lower-boundedness of the penalized image over `[mL, mH]` under PSD weights `W`, `0 ≤ β`, and
a uniform lower bound `r₀ ≤ α * R m'`. -/
theorem bddBelow_phiPenalized_image (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) {β : ℝ} (hβ : 0 ≤ β) (α : ℝ) (R : (N → ℝ) → ℝ)
    (mL mH : N → ℝ) {r₀ : ℝ} (hr₀ : ∀ m', isBoxFeasible mL mH m' → r₀ ≤ α * R m') :
    BddBelow ((fun p : (N → ℝ) × (S → F → N → ℂ) ↦
        phiPenalized L ω P W q dObs β α R p.1 p.2) '' {p | isBoxFeasible mL mH p.1}) := by
  refine ⟨r₀, ?_⟩; rintro _ ⟨p, hp, rfl⟩; dsimp only; rw [phiPenalized_def, phiConstrained_def]
  have hmisfit : 0 ≤ ∑ j : F, ∑ s : S,
      weightedVecNormSq (W s j) ((ofRealMat (P s))ᵀ *ᵥ p.2 s j - dObs s j) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg (hW s j) _
  linarith [mul_nonneg hβ (pdeResidualSq_nonneg L ω q p.1 p.2), hr₀ p.1 hp]
/-- Global relaxation inequality: the infimum of `phiPenalized` over box-feasible `(m, u)` is at
most the infimum of `phiReduced` over box-feasible `m` (guarded by `mL ≤ mH` and `BddBelow`). -/
theorem phiPenalized_min_le_phiReduced_min (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) {mL mH : N → ℝ} (hm : mL ≤ mH)
    (hunit : ∀ m' j, isBoxFeasible mL mH m' → IsUnit (helmholtzOp L (ω j) m'))
    (hbdd : BddBelow ((fun p : (N → ℝ) × (S → F → N → ℂ) ↦
      phiPenalized L ω P W q dObs β α R p.1 p.2) '' {p | isBoxFeasible mL mH p.1})) :
    sInf ((fun p : (N → ℝ) × (S → F → N → ℂ) ↦
        phiPenalized L ω P W q dObs β α R p.1 p.2) '' {p | isBoxFeasible mL mH p.1}) ≤
      sInf ((phiReduced L ω P W q dObs α R) '' {m' | isBoxFeasible mL mH m'}) := by
  refine csInf_le_csInf hbdd ⟨_, mL, isBoxFeasible_self_left hm, rfl⟩ ?_
  rintro y ⟨m', hm', rfl⟩
  exact ⟨(m', fun s j ↦ fwiState L (ω j) m' (q s)), hm',
    phiPenalized_eq_phiReduced_of_fwiState L ω P W q dObs β α R (hunit m' · hm')⟩
/-- Minimizer-form relaxation: any global minimizer `(mPen, uPen)` of `phiPenalized` on the box
achieves value at most `phiReduced` at any box-feasible `mRed` with invertible Helmholtz op. -/
theorem phiPenalized_le_phiReduced_of_isMinOn (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (β α : ℝ) (R : (N → ℝ) → ℝ) (mL mH : N → ℝ) {mPen mRed : N → ℝ} {uPen : S → F → N → ℂ}
    (hmin : IsMinOn (fun p : (N → ℝ) × (S → F → N → ℂ) ↦
      phiPenalized L ω P W q dObs β α R p.1 p.2) {p | isBoxFeasible mL mH p.1} (mPen, uPen))
    (hmRed : isBoxFeasible mL mH mRed) (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) mRed)) :
    phiPenalized L ω P W q dObs β α R mPen uPen ≤ phiReduced L ω P W q dObs α R mRed := by
  have hle := (isMinOn_iff.mp hmin) (mRed, fun s j ↦ fwiState L (ω j) mRed (q s)) hmRed
  dsimp only at hle; rwa [phiPenalized_eq_phiReduced_of_fwiState L ω P W q dObs β α R hunit] at hle
/-- Penalty squeeze bound: for `0 < β`, PSD `W s j`, and `r₀ ≤ α * R m`,
`pdeResidualSq L ω q m u ≤ (phiPenalized L ω P W q dObs β α R m u - r₀) / β`. -/
theorem pdeResidualSq_le_div_beta (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (q : S → N → ℂ)
    (dObs : S → F → M → ℂ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (R : (N → ℝ) → ℝ)
    {m : N → ℝ} {r₀ : ℝ} (hr₀ : r₀ ≤ α * R m) (u : S → F → N → ℂ) :
    pdeResidualSq L ω q m u ≤ (phiPenalized L ω P W q dObs β α R m u - r₀) / β := by
  rw [le_div_iff₀' hβ, phiPenalized_def, phiConstrained_def]
  have hmisfit : 0 ≤ ∑ j : F, ∑ s : S,
      weightedVecNormSq (W s j) ((ofRealMat (P s))ᵀ *ᵥ u s j - dObs s j) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg (hW s j) _
  linarith
end Penalized

/-! ### 4. Extended-Source Formulation (``) -/

section ExtendedSource
variable {N M S F : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype S] [Fintype F]

/-- Extended-source FWI objective ``. -/
def phiExtSrc (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ)
    (dObs : S → F → M → ℂ) (Ws : S → Matrix N N ℂ) (β α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (z : S → N → ℂ) : ℝ :=
  (∑ s : S, ∑ j : F, weightedVecNormSq (W s j)
    ((ofRealMat (P s))ᵀ *ᵥ fwiState L (ω j) m (z s) - dObs s j)) +
    β * (∑ s : S, weightedVecNormSq (Ws s) (z s)) + α * R m
theorem phiExtSrc_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (dObs : S → F → M → ℂ) (Ws : S → Matrix N N ℂ) (β α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (z : S → N → ℂ) :
    phiExtSrc L ω P W dObs Ws β α R m z = (∑ s : S, ∑ j : F, weightedVecNormSq (W s j)
      ((ofRealMat (P s))ᵀ *ᵥ fwiState L (ω j) m (z s) - dObs s j)) +
      β * (∑ s : S, weightedVecNormSq (Ws s) (z s)) + α * R m := by rfl
/-- Expressing `phiExtSrc` via `fwiMisfit L ω P W 0 z dObs m`. -/
theorem phiExtSrc_eq_fwiMisfit_add (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (dObs : S → F → M → ℂ) (Ws : S → Matrix N N ℂ) (β α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (z : S → N → ℂ) : phiExtSrc L ω P W dObs Ws β α R m z =
      fwiMisfit L ω P W 0 z dObs m + β * (∑ s : S, weightedVecNormSq (Ws s) (z s)) + α * R m := by
  rw [phiExtSrc_def, fwiMisfit_def, Finset.sum_comm]
  simp_rw [fwiMisfitTerm_def, Pi.zero_apply, zero_add]
/-- Nonnegativity of `phiExtSrc` under PSD weights `W s j`, `Ws s`, `0 ≤ β`, `0 ≤ α`, `0 ≤ R m`.
-/
theorem phiExtSrc_nonneg (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    {W : S → F → Matrix M M ℂ} (hW : ∀ s j, (W s j).PosSemidef) (dObs : S → F → M → ℂ)
    {Ws : S → Matrix N N ℂ} (hWs : ∀ s, (Ws s).PosSemidef) {β α : ℝ} (hβ : 0 ≤ β)
    (hα : 0 ≤ α) {R : (N → ℝ) → ℝ} {m : N → ℝ} (hR : 0 ≤ R m) (z : S → N → ℂ) :
    0 ≤ phiExtSrc L ω P W dObs Ws β α R m z :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦
    weightedVecNormSq_nonneg (hW s j) _) (mul_nonneg hβ (Finset.sum_nonneg fun s _ ↦
    weightedVecNormSq_nonneg (hWs s) _))) (mul_nonneg hα hR)
/-- Monotonicity of `phiExtSrc` with respect to `β` when each `Ws s` is positive semidefinite. -/
theorem phiExtSrc_mono_beta (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (dObs : S → F → M → ℂ) {Ws : S → Matrix N N ℂ}
    (hWs : ∀ s, (Ws s).PosSemidef) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (α : ℝ) (R : (N → ℝ) → ℝ)
    (m : N → ℝ) (z : S → N → ℂ) :
    phiExtSrc L ω P W dObs Ws β₁ α R m z ≤ phiExtSrc L ω P W dObs Ws β₂ α R m z :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ
    (Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg (hWs s) _))) le_rfl
/-- Exact reduction of `phiExtSrc` at `z = q` to `phiReduced` when `Ws` assigns 0 penalty. -/
theorem phiExtSrc_at_q_eq_phiReduced (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ) (Ws : S → Matrix N N ℂ)
    (hWq : ∀ s, weightedVecNormSq (Ws s) (q s) = 0) (β α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiExtSrc L ω P W dObs Ws β α R m q = phiReduced L ω P W q dObs α R m := by
  rw [phiExtSrc_def, phiReduced_eq_sum, Finset.sum_comm]
  simp_rw [hWq, Finset.sum_const_zero, mul_zero, add_zero]
/-- Exact reduction of `phiExtSrc` at `z = q` to `phiReduced` whenever `∀ s, Ws s *ᵥ q s = 0`. -/
theorem phiExtSrc_at_q_eq_phiReduced_of_mulVec (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : S → Matrix N M ℝ) (W : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    (Ws : S → Matrix N N ℂ) (hWq : ∀ s, Ws s *ᵥ q s = 0) (β α : ℝ) (R : (N → ℝ) → ℝ)
    (m : N → ℝ) : phiExtSrc L ω P W dObs Ws β α R m q = phiReduced L ω P W q dObs α R m :=
  phiExtSrc_at_q_eq_phiReduced L ω P W q dObs Ws (fun s ↦ by
    rw [weightedVecNormSq_def, hWq s, dotProduct_zero, Complex.zero_re]) β α R m
/-- Offset expansion `z = q + δz` in `phiExtSrc` when `Ws s` is Hermitian and `Ws s *ᵥ q s = 0`.
-/
theorem phiExtSrc_offset_eq_fwiMisfit (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q δz : S → N → ℂ) (dObs : S → F → M → ℂ)
    {Ws : S → Matrix N N ℂ} (hHerm : ∀ s, (Ws s).IsHermitian) (hWq : ∀ s, Ws s *ᵥ q s = 0)
    (β α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiExtSrc L ω P W dObs Ws β α R m (q + δz) = fwiMisfit L ω P W q δz dObs m +
      β * (∑ s : S, weightedVecNormSq (Ws s) (δz s)) + α * R m := by
  rw [phiExtSrc_def, fwiMisfit_def, Finset.sum_comm]; simp_rw [Pi.add_apply, fwiMisfitTerm_def]
  congr 1; congr 1; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [weightedVecNormSq_add_eq (hHerm s)]
  have h1 : weightedVecNormSq (Ws s) (q s) = 0 := by
    rw [weightedVecNormSq_def, hWq s, dotProduct_zero, Complex.zero_re]
  have h2 : Complex.re (star (q s) ⬝ᵥ (Ws s *ᵥ δz s)) = 0 := by
    have hcomm := congrArg Complex.re ((hHerm s).star_dotProduct_mulVec_comm (q s) (δz s))
    rw [hWq s, dotProduct_zero, Complex.zero_re] at hcomm
    simpa only [Complex.star_def, Complex.conj_re] using hcomm
  rw [h1, h2, mul_zero, zero_add, zero_add]
/-- Offset bridge between `phiReduced` at `q + δz` (the misfit + regularizer convention of
``) and `phiExtSrc` when `Ws s` is Hermitian and `Ws s *ᵥ q s = 0`. -/
theorem phiReduced_eq_phiExtSrc_offset (L : Matrix N N ℂ) (ω : F → ℝ) (P : S → Matrix N M ℝ)
    (W : S → F → Matrix M M ℂ) (q δz : S → N → ℂ) (dObs : S → F → M → ℂ)
    {Ws : S → Matrix N N ℂ} (hHerm : ∀ s, (Ws s).IsHermitian) (hWq : ∀ s, Ws s *ᵥ q s = 0)
    (β α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiReduced L ω P W (q + δz) dObs α R m = phiExtSrc L ω P W dObs Ws β α R m (q + δz) -
      β * (∑ s : S, weightedVecNormSq (Ws s) (δz s)) := by
  rw [phiReduced_def, phiExtSrc_offset_eq_fwiMisfit L ω P W q δz dObs hHerm hWq β α R m]
  have hmis : fwiMisfit L ω P W (q + δz) 0 dObs m = fwiMisfit L ω P W q δz dObs m := by
    simp only [fwiMisfit_def, Pi.zero_apply, add_zero, Pi.add_apply]
  rw [hmis]; ring
end ExtendedSource

/-! ### 5. Split Simultaneous-Sources Formulation & Data Subproblem (``) -/

section SplitSimultaneous
variable {N U M S F : Type*}

section SplitObj
variable [Fintype N] [DecidableEq N] [Fintype U] [Fintype M] [Fintype S] [Fintype F]

/-- Split simultaneous-sources FWI objective `` over `(m, dHat)`. -/
def phiReducedSplit (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η α : ℝ) (R : (N → ℝ) → ℝ)
    (m : N → ℝ) (dHat : S → F → U → ℂ) : ℝ :=
  (∑ j : F, ∑ s : S, (weightedVecNormSq (SigmaJInv j)
      ((ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s) - dHat s j) +
    η * weightedVecNormSq (SigmaSJInv s j) ((ofRealMat (hatP s))ᵀ *ᵥ dHat s j - dObs s j))) +
    α * R m
theorem phiReducedSplit_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η α : ℝ) (R : (N → ℝ) → ℝ)
    (m : N → ℝ) (dHat : S → F → U → ℂ) :
    phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m dHat = (∑ j : F, ∑ s : S,
      (weightedVecNormSq (SigmaJInv j)
          ((ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s) - dHat s j) +
        η * weightedVecNormSq (SigmaSJInv s j) ((ofRealMat (hatP s))ᵀ *ᵥ dHat s j - dObs s j))) +
      α * R m := by rfl
/-- Evaluating `phiReducedSplit` at `dHat s j = Pᵀ *ᵥ fwiState L (ω j) m (q s)` cancels the
first term and yields `η * fwiMisfit L ω P_sub SigmaSJInv q 0 dObs m + α * R m` whenever
`∀ s, P_sub s = P * hatP s`. -/
theorem phiReducedSplit_at_predicted_eq (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (P_sub : S → Matrix N M ℝ) (hP : ∀ s, P_sub s = P * hatP s)
    (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m
        (fun s j ↦ (ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s)) =
      η * fwiMisfit L ω P_sub SigmaSJInv q 0 dObs m + α * R m := by
  rw [phiReducedSplit_def, fwiMisfit_def]
  simp_rw [sub_self, weightedVecNormSq_zero, zero_add, fwiMisfitTerm_def, Pi.zero_apply, add_zero,
    ← Finset.mul_sum]
  congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ofRealMat_mul, ← hP s]
/-- Specialization of `phiReducedSplit_at_predicted_eq` at `η = 1`, recovering `phiReduced`. -/
theorem phiReducedSplit_at_predicted_one (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (P_sub : S → Matrix N M ℝ) (hP : ∀ s, P_sub s = P * hatP s)
    (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs 1 α R m
        (fun s j ↦ (ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s)) =
      phiReduced L ω P_sub SigmaSJInv q dObs α R m := by
  rw [phiReducedSplit_at_predicted_eq L ω P hatP P_sub hP SigmaJInv SigmaSJInv q dObs 1 α R m,
    one_mul, phiReduced_def]
end SplitObj

/-- Matrix column-stack identity (``, first equality):
`∑ s, ‖Pᵀ *ᵥ fwiState ... - dHatJ s‖_{SigmaJInv}² = ‖Pᵀ * H⁻¹ * Q - Dhat‖_{SigmaJInv}²`. -/
theorem sum_splitDataResidual_eq_weightedMatNormSq [Fintype N] [DecidableEq N] [Fintype U]
    [Fintype S] (L : Matrix N N ℂ) (ωj : ℝ) (P : Matrix N U ℝ) (SigmaJInv : Matrix U U ℂ)
    (q : S → N → ℂ) (dHatJ : S → U → ℂ) (m : N → ℝ) :
    ∑ s : S, weightedVecNormSq SigmaJInv ((ofRealMat P)ᵀ *ᵥ fwiState L ωj m (q s) - dHatJ s) =
      weightedMatNormSq SigmaJInv
        ((ofRealMat P)ᵀ * (helmholtzOp L ωj m)⁻¹ * (Matrix.of fun i s ↦ q s i) -
          Matrix.of fun u s ↦ dHatJ s u) := by
  rw [weightedMatNormSq_eq_sum_cols]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (weightedVecNormSq SigmaJInv) ?_; ext u
  simp only [Pi.sub_apply, Matrix.col_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, fwiState_def, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (· - dHatJ s u) (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
/-- Summed column-stack form of the first term in `phiReducedSplit` over all frequencies `j : F`.
-/
theorem sum_phiReducedSplit_firstTerm_eq [Fintype N] [DecidableEq N] [Fintype U] [Fintype S]
    [Fintype F] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (SigmaJInv : F → Matrix U U ℂ) (q : S → N → ℂ) (dHat : S → F → U → ℂ) (m : N → ℝ) :
    ∑ j : F, ∑ s : S,
        weightedVecNormSq (SigmaJInv j) ((ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s) - dHat s j) =
      ∑ j : F, weightedMatNormSq (SigmaJInv j)
        ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Matrix.of fun i s ↦ q s i) -
          Matrix.of fun u s ↦ dHat s j u) :=
  Finset.sum_congr rfl fun j _ ↦
    sum_splitDataResidual_eq_weightedMatNormSq L (ω j) P (SigmaJInv j) q (fun s ↦ dHat s j) m

/-- Normal-equation matrix `Σ_j⁻¹ + η • (P̂_s * Σ_{sj}⁻¹ * P̂_sᵀ)` for ``. -/
def splitDataMatrix [Fintype M] (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ)
    (SigmaSJInv : S → F → Matrix M M ℂ) (η : ℝ) (s : S) (j : F) : Matrix U U ℂ :=
  SigmaJInv j + ((η : ℝ) : ℂ) • (ofRealMat (hatP s) * SigmaSJInv s j * (ofRealMat (hatP s))ᵀ)
theorem splitDataMatrix_def [Fintype M] (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ)
    (SigmaSJInv : S → F → Matrix M M ℂ) (η : ℝ) (s : S) (j : F) :
    splitDataMatrix hatP SigmaJInv SigmaSJInv η s j = SigmaJInv j +
      ((η : ℝ) : ℂ) • (ofRealMat (hatP s) * SigmaSJInv s j * (ofRealMat (hatP s))ᵀ) := by rfl
section SplitDataDefs
variable [Fintype N] [DecidableEq N] [Fintype U] [Fintype M]
/-- Right-hand side `Σ_j⁻¹ (Pᵀ H(m, ω_j)⁻¹ q_s) + η • ((P̂_s * Σ_{sj}⁻¹) d_{sj}^{obs})`. -/
def splitDataRHS (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η : ℝ) (m : N → ℝ) (s : S) (j : F) : U → ℂ :=
  SigmaJInv j *ᵥ ((ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s)) +
    ((η : ℝ) : ℂ) • ((ofRealMat (hatP s) * SigmaSJInv s j) *ᵥ dObs s j)
theorem splitDataRHS_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η : ℝ) (m : N → ℝ) (s : S) (j : F) :
    splitDataRHS L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j =
      SigmaJInv j *ᵥ ((ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s)) +
        ((η : ℝ) : ℂ) • ((ofRealMat (hatP s) * SigmaSJInv s j) *ᵥ dObs s j) := by rfl
/-- Closed-form optimal split data `dHat*_{sj} = splitDataMatrix⁻¹ *ᵥ splitDataRHS`. -/
def splitDataOpt [DecidableEq U] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η : ℝ) (m : N → ℝ) (s : S) (j : F) : U → ℂ :=
  (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)⁻¹ *ᵥ
    splitDataRHS L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j
theorem splitDataOpt_def [DecidableEq U] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ) (SigmaSJInv : S → F → Matrix M M ℂ)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η : ℝ) (m : N → ℝ) (s : S) (j : F) :
    splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j =
      (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)⁻¹ *ᵥ
        splitDataRHS L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j := by rfl
/-- `splitDataOpt` solves the normal equation `splitDataMatrix *ᵥ dHat* = splitDataRHS`. -/
theorem splitDataMatrix_mulVec_splitDataOpt [DecidableEq U] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N U ℝ) (hatP : S → Matrix U M ℝ) (SigmaJInv : F → Matrix U U ℂ)
    (SigmaSJInv : S → F → Matrix M M ℂ) (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η : ℝ)
    (m : N → ℝ) (s : S) (j : F) (hunit : IsUnit (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)) :
    splitDataMatrix hatP SigmaJInv SigmaSJInv η s j *ᵥ
        splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j =
      splitDataRHS L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j := by
  rw [splitDataOpt_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
end SplitDataDefs

/-- Hermitian symmetry of `splitDataMatrix` when `SigmaJInv j` and `SigmaSJInv s j` are
Hermitian. -/
theorem splitDataMatrix_isHermitian [Fintype M] (hatP : S → Matrix U M ℝ)
    {SigmaJInv : F → Matrix U U ℂ} {SigmaSJInv : S → F → Matrix M M ℂ}
    (hJ : ∀ j, (SigmaJInv j).IsHermitian) (hSJ : ∀ s j, (SigmaSJInv s j).IsHermitian)
    (η : ℝ) (s : S) (j : F) : (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j).IsHermitian := by
  rw [splitDataMatrix_def]
  have hterm : (ofRealMat (hatP s) * SigmaSJInv s j * (ofRealMat (hatP s))ᵀ).IsHermitian := by
    rw [show (ofRealMat (hatP s) : Matrix U M ℂ)ᵀ = (ofRealMat (hatP s))ᴴ from by simp]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.isHermitian_conjTranspose_mul_mul (ofRealMat (hatP s))ᴴ (hSJ s j)
  refine (hJ j).add ?_; ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    Complex.star_def, Complex.conj_ofReal]
  exact congrArg ((η : ℂ) * ·) (by simpa [Complex.star_def] using hterm.apply a b)
/-- Positive semidefiniteness of `splitDataMatrix` when `SigmaJInv j` and `SigmaSJInv s j` are
positive semidefinite and `0 ≤ η`. -/
theorem splitDataMatrix_posSemidef [Fintype M] (hatP : S → Matrix U M ℝ)
    {SigmaJInv : F → Matrix U U ℂ} {SigmaSJInv : S → F → Matrix M M ℂ}
    (hJ : ∀ j, (SigmaJInv j).PosSemidef) (hSJ : ∀ s j, (SigmaSJInv s j).PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) (s : S) (j : F) :
    (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j).PosSemidef := by
  rw [splitDataMatrix_def]
  have hterm : (ofRealMat (hatP s) * SigmaSJInv s j * (ofRealMat (hatP s))ᵀ).PosSemidef := by
    rw [show (ofRealMat (hatP s) : Matrix U M ℂ)ᵀ = (ofRealMat (hatP s))ᴴ from by simp]
    exact (hSJ s j).mul_mul_conjTranspose_same (ofRealMat (hatP s))
  refine (hJ j).add ?_
  rw [show ((η : ℝ) : ℂ) • (ofRealMat (hatP s) * SigmaSJInv s j * (ofRealMat (hatP s))ᵀ) =
    η • (ofRealMat (hatP s) * SigmaSJInv s j * (ofRealMat (hatP s))ᵀ) from by
    ext a b; simp [Complex.real_smul]]
  exact hterm.smul hη
/-- Positive definiteness of `splitDataMatrix` when `SigmaJInv j` is positive definite,
`SigmaSJInv s j` is positive semidefinite, and `0 ≤ η`. -/
theorem splitDataMatrix_posDef [Fintype M] (hatP : S → Matrix U M ℝ)
    {SigmaJInv : F → Matrix U U ℂ} {SigmaSJInv : S → F → Matrix M M ℂ}
    (hJ : ∀ j, (SigmaJInv j).PosDef) (hSJ : ∀ s j, (SigmaSJInv s j).PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) (s : S) (j : F) :
    (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j).PosDef :=
  (show splitDataMatrix hatP SigmaJInv SigmaSJInv η s j = SigmaJInv j +
    splitDataMatrix hatP 0 SigmaSJInv η s j from by simp [splitDataMatrix_def]) ▸
    (hJ j).add_posSemidef (splitDataMatrix_posSemidef hatP (fun _ ↦ Matrix.PosSemidef.zero)
      hSJ hη s j)
/-- Invertibility (`IsUnit`) of `splitDataMatrix` when `SigmaJInv j` is positive definite,
`SigmaSJInv s j` is positive semidefinite, and `0 ≤ η`. -/
theorem splitDataMatrix_isUnit [Fintype U] [DecidableEq U] [Fintype M]
    (hatP : S → Matrix U M ℝ) {SigmaJInv : F → Matrix U U ℂ}
    {SigmaSJInv : S → F → Matrix M M ℂ} (hJ : ∀ j, (SigmaJInv j).PosDef)
    (hSJ : ∀ s j, (SigmaSJInv s j).PosSemidef) {η : ℝ} (hη : 0 ≤ η) (s : S) (j : F) :
    IsUnit (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j) :=
  (splitDataMatrix_posDef hatP hJ hSJ hη s j).isUnit

private lemma splitData_quad_term_taylor [Fintype U] [Fintype M] (B : Matrix U M ℝ)
    {A₁ : Matrix U U ℂ} (hA₁ : A₁.IsHermitian) {A₂ : Matrix M M ℂ} (hA₂ : A₂.IsHermitian)
    (v : U → ℂ) (d : M → ℂ) (η : ℝ) (x y : U → ℂ) :
    (weightedVecNormSq A₁ (v - x) + η * weightedVecNormSq A₂ ((ofRealMat B)ᵀ *ᵥ x - d)) -
        (weightedVecNormSq A₁ (v - y) + η * weightedVecNormSq A₂ ((ofRealMat B)ᵀ *ᵥ y - d)) =
      2 * Complex.re (star ((A₁ + ((η : ℝ) : ℂ) • (ofRealMat B * A₂ * (ofRealMat B)ᵀ)) *ᵥ y -
          (A₁ *ᵥ v + ((η : ℝ) : ℂ) • ((ofRealMat B * A₂) *ᵥ d))) ⬝ᵥ (x - y)) +
        weightedVecNormSq (A₁ + ((η : ℝ) : ℂ) • (ofRealMat B * A₂ * (ofRealMat B)ᵀ)) (x - y) := by
  set δ := x - y
  have hvx : v - x = (v - y) - δ := by simp [δ, sub_sub_sub_cancel_right]
  have hBx : (ofRealMat B)ᵀ *ᵥ x - d = ((ofRealMat B)ᵀ *ᵥ y - d) + (ofRealMat B)ᵀ *ᵥ δ := by
    rw [sub_add_eq_add_sub, ← Matrix.mulVec_add, show y + δ = x by simp [δ]]
  rw [hvx, hBx, weightedVecNormSq_sub_eq hA₁ (v - y) δ,
    weightedVecNormSq_add_eq hA₂ ((ofRealMat B)ᵀ *ᵥ y - d) ((ofRealMat B)ᵀ *ᵥ δ)]
  have hquadB : weightedVecNormSq A₂ ((ofRealMat B)ᵀ *ᵥ δ) =
      weightedVecNormSq (ofRealMat B * A₂ * (ofRealMat B)ᵀ) δ := by
    rw [weightedVecNormSq_def, weightedVecNormSq_def]; congr 1
    rw [Matrix.star_mulVec, show ((ofRealMat B)ᵀ : Matrix M U ℂ)ᴴ = ofRealMat B by simp,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
  have hcross1 : -(star (v - y) ⬝ᵥ (A₁ *ᵥ δ)) = star (A₁ *ᵥ (y - v)) ⬝ᵥ δ := by
    rw [← neg_dotProduct, ← star_neg, neg_sub, Matrix.star_mulVec, hA₁.eq, Matrix.dotProduct_mulVec]
  have hcross2 : star ((ofRealMat B)ᵀ *ᵥ y - d) ⬝ᵥ (A₂ *ᵥ ((ofRealMat B)ᵀ *ᵥ δ)) =
      star ((ofRealMat B * A₂) *ᵥ ((ofRealMat B)ᵀ *ᵥ y - d)) ⬝ᵥ δ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, hA₂.eq,
      show (ofRealMat B : Matrix U M ℂ)ᴴ = (ofRealMat B)ᵀ by simp,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hKδ : weightedVecNormSq (A₁ + ((η : ℝ) : ℂ) • (ofRealMat B * A₂ * (ofRealMat B)ᵀ)) δ =
      weightedVecNormSq A₁ δ + η * weightedVecNormSq (ofRealMat B * A₂ * (ofRealMat B)ᵀ) δ := by
    rw [weightedVecNormSq_def, weightedVecNormSq_def, weightedVecNormSq_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      re_ofReal_mul]
  have hlin : Complex.re (star (A₁ *ᵥ (y - v)) ⬝ᵥ δ) +
        η * Complex.re (star ((ofRealMat B * A₂) *ᵥ ((ofRealMat B)ᵀ *ᵥ y - d)) ⬝ᵥ δ) =
      Complex.re (star ((A₁ + ((η : ℝ) : ℂ) • (ofRealMat B * A₂ * (ofRealMat B)ᵀ)) *ᵥ y -
        (A₁ *ᵥ v + ((η : ℝ) : ℂ) • ((ofRealMat B * A₂) *ᵥ d))) ⬝ᵥ δ) := by
    rw [← re_ofReal_mul, ← Complex.add_re]; congr 1
    rw [← smul_eq_mul, ← smul_dotProduct, show ((η : ℝ) : ℂ) • star ((ofRealMat B * A₂) *ᵥ
        ((ofRealMat B)ᵀ *ᵥ y - d)) = star (((η : ℝ) : ℂ) • ((ofRealMat B * A₂) *ᵥ
        ((ofRealMat B)ᵀ *ᵥ y - d))) by simp, ← add_dotProduct, ← star_add]
    congr 2; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, smul_sub]; abel
  have hre1 : -Complex.re (star (v - y) ⬝ᵥ (A₁ *ᵥ δ)) =
      Complex.re (star (A₁ *ᵥ (y - v)) ⬝ᵥ δ) := by rw [← Complex.neg_re, hcross1]
  have hre2 := congrArg Complex.re hcross2; rw [hre2, hquadB, hKδ]; linarith

section SplitOptimality
variable [Fintype N] [DecidableEq N] [Fintype U] [DecidableEq U] [Fintype M] [Fintype S] [Fintype F]

/-- Exact completion-of-squares identity for `phiReducedSplit` around `splitDataOpt` under
Hermitian covariances and invertibility of `splitDataMatrix`. -/
theorem phiReducedSplit_sub_splitDataOpt_eq_sum (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N U ℝ) (hatP : S → Matrix U M ℝ) {SigmaJInv : F → Matrix U U ℂ}
    {SigmaSJInv : S → F → Matrix M M ℂ} (hJ : ∀ j, (SigmaJInv j).IsHermitian)
    (hSJ : ∀ s j, (SigmaSJInv s j).IsHermitian) (q : S → N → ℂ) (dObs : S → F → M → ℂ) (η α : ℝ)
    (R : (N → ℝ) → ℝ) (hunit : ∀ s j, IsUnit (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j))
    (m : N → ℝ) (dHat : S → F → U → ℂ) :
    phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m dHat -
        phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m
          (splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m) =
      ∑ j : F, ∑ s : S, weightedVecNormSq (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)
        (dHat s j - splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j) := by
  rw [phiReducedSplit_def, phiReducedSplit_def, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsol := splitDataMatrix_mulVec_splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j
    (hunit s j)
  have ht := splitData_quad_term_taylor (hatP s) (hJ j) (hSJ s j)
    ((ofRealMat P)ᵀ *ᵥ fwiState L (ω j) m (q s)) (dObs s j) η (dHat s j)
    (splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j)
  rw [← splitDataMatrix_def, ← splitDataRHS_def, hsol, sub_self, star_zero, zero_dotProduct,
    Complex.zero_re, mul_zero, zero_add] at ht; exact ht
/-- Completion-of-squares identity under `PosDef` `SigmaJInv`, `PosSemidef` `SigmaSJInv`, and
`0 ≤ η` (invertibility of `splitDataMatrix` is automatic). -/
theorem phiReducedSplit_sub_splitDataOpt_eq_sum_of_posDef (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N U ℝ) (hatP : S → Matrix U M ℝ) {SigmaJInv : F → Matrix U U ℂ}
    {SigmaSJInv : S → F → Matrix M M ℂ} (hJ : ∀ j, (SigmaJInv j).PosDef)
    (hSJ : ∀ s j, (SigmaSJInv s j).PosSemidef) (q : S → N → ℂ) (dObs : S → F → M → ℂ)
    {η : ℝ} (hη : 0 ≤ η) (α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (dHat : S → F → U → ℂ) :
    phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m dHat -
        phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m
          (splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m) =
      ∑ j : F, ∑ s : S, weightedVecNormSq (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)
        (dHat s j - splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j) :=
  phiReducedSplit_sub_splitDataOpt_eq_sum L ω P hatP (fun j ↦ (hJ j).isHermitian)
    (fun s j ↦ (hSJ s j).isHermitian) q dObs η α R (splitDataMatrix_isUnit hatP hJ hSJ hη) m dHat
/-- Global optimality inequality: `splitDataOpt` minimizes `phiReducedSplit ... m ·` over all
`dHat`. -/
theorem phiReducedSplit_splitDataOpt_le (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) {SigmaJInv : F → Matrix U U ℂ} {SigmaSJInv : S → F → Matrix M M ℂ}
    (hJ : ∀ j, (SigmaJInv j).PosDef) (hSJ : ∀ s j, (SigmaSJInv s j).PosSemidef)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) {η : ℝ} (hη : 0 ≤ η) (α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (dHat : S → F → U → ℂ) :
    phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m
        (splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m) ≤
      phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m dHat := by
  have hdiff := phiReducedSplit_sub_splitDataOpt_eq_sum_of_posDef L ω P hatP hJ hSJ q dObs hη
    α R m dHat
  have hnn : 0 ≤ ∑ j : F, ∑ s : S,
      weightedVecNormSq (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)
        (dHat s j - splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ weightedVecNormSq_nonneg
      (splitDataMatrix_posSemidef hatP (fun j ↦ (hJ j).posSemidef) hSJ hη s j) _
  linarith
/-- Unique global minimizer `iff` theorem for the split data subproblem: `dHat` globally minimizes
`phiReducedSplit ... m ·` iff `dHat = splitDataOpt ... m`. -/
theorem isMin_phiReducedSplit_dHat_iff (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N U ℝ)
    (hatP : S → Matrix U M ℝ) {SigmaJInv : F → Matrix U U ℂ} {SigmaSJInv : S → F → Matrix M M ℂ}
    (hJ : ∀ j, (SigmaJInv j).PosDef) (hSJ : ∀ s j, (SigmaSJInv s j).PosSemidef)
    (q : S → N → ℂ) (dObs : S → F → M → ℂ) {η : ℝ} (hη : 0 ≤ η) (α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (dHat : S → F → U → ℂ) :
    IsMinOn (phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs η α R m) Set.univ dHat ↔
      dHat = splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun dHat' _ ↦
    phiReducedSplit_splitDataOpt_le L ω P hatP hJ hSJ q dObs hη α R m dHat'⟩
  have hle := isMinOn_iff.mp hmin (splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m)
    (Set.mem_univ _)
  have hdiff := phiReducedSplit_sub_splitDataOpt_eq_sum_of_posDef L ω P hatP hJ hSJ q dObs hη
    α R m dHat
  have hnn : ∀ j s, 0 ≤ weightedVecNormSq (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)
      (dHat s j - splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j) := fun j s ↦
    weightedVecNormSq_nonneg (splitDataMatrix_posSemidef hatP
      (fun j ↦ (hJ j).posSemidef) hSJ hη s j) _
  have hsum_zero : ∑ j : F, ∑ s : S,
      weightedVecNormSq (splitDataMatrix hatP SigmaJInv SigmaSJInv η s j)
        (dHat s j - splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs η m s j) = 0 :=
    le_antisymm (by linarith)
      (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ Finset.sum_nonneg (s := Finset.univ) fun s _ ↦
        hnn j s)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ hnn j s] at hsum_zero
  ext s j u; have hjs := hsum_zero j (Finset.mem_univ j)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ hnn j s'] at hjs
  exact congrFun (sub_eq_zero.mp ((weightedVecNormSq_eq_zero_iff
    (splitDataMatrix_posDef hatP hJ hSJ hη s j) _).mp (hjs s (Finset.mem_univ s)))) u
end SplitOptimality
end SplitSimultaneous

/-! ### 6. Concrete `Fin 2` Positive and Negative Witnesses -/

section Witnesses

private lemma fin_two_laplacian_inv_one :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let m : Fin 2 → ℝ := fun _ ↦ 1
    IsUnit (helmholtzOp L 1 m) ∧
      (helmholtzOp L 1 m)⁻¹ = Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ) := by
  intro L m; let hInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ)
  have hmul : helmholtzOp L 1 m * hInv = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [L, m, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmul' : hInv * helmholtzOp L 1 m = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [L, m, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨⟨⟨helmholtzOp L 1 m, hInv, hmul, hmul'⟩, rfl⟩, Matrix.inv_eq_right_inv hmul⟩
private lemma fin_two_state_col0 :
    fwiState (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else -1) 1 (fun _ ↦ 1)
      (fun i ↦ if i = 0 then 1 else 0) = fun i ↦ if i = 0 then (3 / 8 : ℂ) else (1 / 8) := by
  ext i; rw [fwiState_def, fin_two_laplacian_inv_one.2]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]
/-- Concrete nontrivial `Fin 2` witness for box feasibility (and failure outside the box),
PDE elimination `phiConstrained = phiReduced`, non-feasibility of an observation-matching `uBad`,
and strict penalty relaxation `phiPenalized < phiReduced`. -/
theorem formulations_elimination_and_relaxation_witness_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1; let P : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let q : Fin 1 → Fin 2 → ℂ := fun _ i ↦ if i = 0 then 1 else 0
    let dObs : Fin 1 → Fin 1 → Fin 2 → ℂ := fun _ _ i ↦ if i = 0 then 1 else 0
    let mL : Fin 2 → ℝ := fun _ ↦ 0; let mH : Fin 2 → ℝ := fun _ ↦ 2; let m : Fin 2 → ℝ := fun _ ↦ 1
    let uFeas : Fin 1 → Fin 1 → Fin 2 → ℂ := fun s j ↦ fwiState L (ω j) m (q s)
    let uBad : Fin 1 → Fin 1 → Fin 2 → ℂ := fun _ _ i ↦ if i = 0 then 1 else 0
    isBoxFeasible mL mH m ∧ ¬ isBoxFeasible mL mH (fun _ ↦ 3) ∧
      isPDEFeasible L ω q m uFeas ∧ ¬ isPDEFeasible L ω q m uBad ∧
      phiConstrained P W dObs 0 (fun _ ↦ 0) m uFeas =
        phiReduced L ω P W q dObs 0 (fun _ ↦ 0) m ∧
      phiPenalized L ω P W q dObs (1 / 100) 0 (fun _ ↦ 0) m uBad <
        phiReduced L ω P W q dObs 0 (fun _ ↦ 0) m := by
  intro L ω P W q dObs mL mH m uFeas uBad; obtain ⟨hunit, _⟩ := fin_two_laplacian_inv_one
  have hm_box : isBoxFeasible mL mH m :=
    (isBoxFeasible_iff_forall mL mH m).mpr fun i ↦ by norm_num [mL, mH, m]
  have hm_out : ¬ isBoxFeasible mL mH (fun _ ↦ 3) := fun h ↦ by
    have h0 := (isBoxFeasible_iff_forall mL mH _).mp h 0; norm_num [mH] at h0
  have hfeas : isPDEFeasible L ω q m uFeas := isPDEFeasible_fwiState L ω q m fun _ ↦ hunit
  have hbad_not : ¬ isPDEFeasible L ω q m uBad := fun h ↦ by
    have h0 := congrFun (h 0 0) 0; simp [L, ω, m, uBad, q, Matrix.mulVec, dotProduct] at h0
  have helim := phiConstrained_eq_phiReduced_of_isPDEFeasible L ω P W q dObs 0 (fun _ ↦ 0)
    (fun _ ↦ hunit) hfeas
  have hred_val : phiReduced L ω P W q dObs 0 (fun _ ↦ 0) m = (13 / 32 : ℝ) := by
    rw [phiReduced_eq_sum]
    simp only [Fin.sum_univ_one, mul_zero, add_zero, P, W, dObs, ofRealMat_one,
      Matrix.transpose_one, Matrix.one_mulVec, show fwiState L (ω 0) m (q 0) = _ from
      fin_two_state_col0, weightedVecNormSq_one, Fin.sum_univ_two]; norm_num
  have hpen_val : phiPenalized L ω P W q dObs (1 / 100) 0 (fun _ ↦ 0) m uBad = (1 / 20 : ℝ) := by
    rw [phiPenalized_def, phiConstrained_def, pdeResidualSq_eq_sum_norm_sq]
    have hres0 : helmholtzOp L (ω 0) m *ᵥ uBad 0 0 - q 0 =
        fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else (-1 : ℂ) := by
      ext i; fin_cases i <;> simp [L, ω, m, uBad, q, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_one, mul_zero, add_zero, P, W, dObs, ofRealMat_one,
      Matrix.transpose_one, Matrix.one_mulVec, weightedVecNormSq_one, Fin.sum_univ_two, hres0]
    norm_num [uBad]
  refine ⟨hm_box, hm_out, hfeas, hbad_not, helim, ?_⟩; rw [hred_val, hpen_val]; norm_num
/-- Concrete nontrivial `Fin 2` witness for the extended-source reduction (`Ws *ᵥ q = 0` gives
zero penalty and equality with `phiReduced`, while a perturbed source incurs positive penalty)
and the split-data subproblem (`splitDataOpt` is a global minimizer, while `0` is not). -/
theorem phiExtSrc_and_splitDataOpt_witness_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_sub : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let hatP : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let SigmaJInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let SigmaSJInv : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
    let q : Fin 1 → Fin 2 → ℂ := fun _ i ↦ if i = 0 then 1 else 0
    let dObs : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ ↦ 1
    let Ws : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let zPert : Fin 1 → Fin 2 → ℂ := fun _ i ↦ if i = 0 then 3 else -1
    let dOpt := splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs 1 m
    (∀ s, Ws s *ᵥ q s = 0) ∧ phiExtSrc L ω P_sub SigmaSJInv dObs Ws 1 0 (fun _ ↦ 0) m q =
        phiReduced L ω P_sub SigmaSJInv q dObs 0 (fun _ ↦ 0) m ∧
      0 < ∑ s : Fin 1, weightedVecNormSq (Ws s) (zPert s) ∧
      IsMinOn (phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs 1 0 (fun _ ↦ 0) m)
        Set.univ dOpt ∧
      ¬ IsMinOn (phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs 1 0 (fun _ ↦ 0) m)
        Set.univ 0 := by
  intro L ω P P_sub hatP SigmaJInv SigmaSJInv q dObs Ws m zPert dOpt
  have hWq : ∀ s, Ws s *ᵥ q s = 0 := fun s ↦ by
    ext i; fin_cases i <;> simp [Ws, q, Matrix.mulVec, dotProduct]
  have hext_eq := phiExtSrc_at_q_eq_phiReduced_of_mulVec L ω P_sub SigmaSJInv q dObs Ws hWq 1 0
    (fun _ ↦ 0) m
  have hpert_pos : 0 < ∑ s : Fin 1, weightedVecNormSq (Ws s) (zPert s) := by
    simp only [Fin.sum_univ_one, weightedVecNormSq_def, Ws, zPert, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; norm_num
  have hopt_min := (isMin_phiReducedSplit_dHat_iff L ω P hatP (fun _ ↦ Matrix.PosDef.one)
    (fun _ _ ↦ Matrix.PosSemidef.one) q dObs zero_le_one 0 (fun _ ↦ 0) m dOpt).mpr rfl
  have hzero_not_min : ¬ IsMinOn (phiReducedSplit L ω P hatP SigmaJInv SigmaSJInv q dObs 1 0
      (fun _ ↦ 0) m) Set.univ 0 := by
    rw [isMin_phiReducedSplit_dHat_iff L ω P hatP (fun _ ↦ Matrix.PosDef.one)
      (fun _ _ ↦ Matrix.PosSemidef.one) q dObs zero_le_one 0 (fun _ ↦ 0) m 0]
    intro h0
    have hK : splitDataMatrix hatP SigmaJInv SigmaSJInv 1 0 0 =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (2 : ℂ) else 1) else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [splitDataMatrix_def, hatP, SigmaJInv, SigmaSJInv, Matrix.mul_apply,
          Function.swap]
      norm_num
    have hK_mul :=
      splitDataMatrix_mulVec_splitDataOpt L ω P hatP SigmaJInv SigmaSJInv q dObs 1 m 0 0
        (splitDataMatrix_isUnit hatP (fun _ ↦ Matrix.PosDef.one)
          (fun _ _ ↦ Matrix.PosSemidef.one) zero_le_one 0 0)
    have h0' := congrFun (congrFun (congrFun h0 0) 0) 0
    rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply] at h0'
    have hrhs0 : splitDataRHS L ω P hatP SigmaJInv SigmaSJInv q dObs 1 m 0 0 0 = (11 / 8 : ℂ) := by
      simp only [splitDataRHS_def, SigmaJInv, SigmaSJInv, P, hatP, dObs, ofRealMat_one,
        Matrix.transpose_one, Matrix.one_mulVec, Matrix.mul_one, show fwiState L (ω 0) m (q 0) = _
        from fin_two_state_col0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one]; norm_num
    have hLHS0 : (splitDataMatrix hatP SigmaJInv SigmaSJInv 1 0 0 *ᵥ dOpt 0 0) 0 =
        2 * dOpt 0 0 0 := by rw [hK]; simp [Matrix.mulVec, dotProduct]
    have hK0 := congrFun hK_mul 0; dsimp only [dOpt] at hK0 hLHS0
    rw [hLHS0, ← h0', mul_zero, hrhs0] at hK0; norm_num at hK0
  exact ⟨hWq, hext_eq, hpert_pos, hopt_min, hzero_not_min⟩
end Witnesses
end
end Papers.arxiv_2102_06014
