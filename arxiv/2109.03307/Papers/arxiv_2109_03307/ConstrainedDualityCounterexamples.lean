module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.ConstrainedDuality
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Duality, Bellman, and LP Counterexamples for Safety-Constrained MDPs

This module formalizes finite multi-state and infinite-carrier counterexamples for Section VIII
and Section IX.A of Rafal Wisniewski and Manuela L. Bujorianu, *Safe Dynamic Programming*
(`arXiv:2109.03307v1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03307.discrepancy_thm1_cor1_lp_hadamard_counterexample`
* `Papers.arxiv_2109_03307.discrepancy_duality_infinite_counterexample`

## Source correspondence

* `\label{Eq.Saddle}`, `\label{Thm.ConstraintOptimisation}`, `\label{Eq.SaddleBellman}`,
  `\label{Subsection.LP}` — `discrepancy_thm1_cor1_lp_hadamard_counterexample`,
  `discrepancy_duality_infinite_counterexample`.

## Formalization notes

* On a 4-state, 2-action MDP (`discrepancy_thm1_cor1_lp_hadamard_counterexample`), uniform safety
  with `|H| ≥ 2` yields a strict Hadamard duality gap `0 < 5 / 2`, unboundedness of the
  vector-`λ` Bellman expression `\label{Eq.SaddleBellman}`, and `5 ≠ 5 / 2` for the vector-`λ` LP.
* On `X = Fin 3, U = ℕ` (`Subsingleton ↥H`), `hadamardDualOpt = 0 < 1 = singleStateConstrainedValue`
  at `p = 1 / 2` and `singleStateConstrainedValue = 0` at `p = 1` is unattained; on `X = ℕ`,
  `U = Unit`, bounded costs and summable Green kernels still allow unbounded
  `l_C(j) = 2 + C 2^{j-1}` (`C > 0`, `μ = 0`) to solve the countable LP and `c = 0` Bellman
  equation strictly above `2` (`discrepancy_duality_infinite_counterexample`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

section Counterexample

private def cexHalfPMF : PMF (Fin 4) :=
  ⟨fun x ↦ if x = 1 then ENNReal.ofReal (1 / 2) else if x = 3 then ENNReal.ofReal (1 / 2) else 0, by
    let f : Fin 4 → ℝ≥0∞ := fun x ↦
      if x = 1 then ENNReal.ofReal (1 / 2) else if x = 3 then ENNReal.ofReal (1 / 2) else 0
    have hsum : ∑ x : Fin 4, f x = 1 := by
      rw [Fin.sum_univ_four]; dsimp only [f]; norm_num
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact hsum ▸ hasSum_fintype f⟩

@[simp] private lemma cexHalfPMF_apply (x : Fin 4) : cexHalfPMF x =
    if x = 1 then ENNReal.ofReal (1 / 2) else if x = 3 then ENNReal.ofReal (1 / 2) else 0 := rfl

private def cexP : Fin 4 → Bool → PMF (Fin 4)
  | 0, _ => cexHalfPMF | 1, true => PMF.pure 3 | 1, false => PMF.pure 2
  | 2, _ => PMF.pure 2 | 3, _ => PMF.pure 3

private def cexR : Bool → Fin 4 → ℝ := fun u x ↦ if u = true ∧ x = 1 then 10 else 0
private abbrev cexU : Set (Fin 4) := {2}
private abbrev cexE : Set (Fin 4) := {3}
private abbrev cexH : Set (Fin 4) := (cexU ∪ cexE)ᶜ
private abbrev cexH1 : ↥cexH := ⟨0, by decide⟩
private abbrev cexH2 : ↥cexH := ⟨1, by decide⟩

private lemma cex_sum_H (f : ↥cexH → ℝ) : ∑ j : ↥cexH, f j = f cexH1 + f cexH2 := by
  rw [show (Finset.univ : Finset ↥cexH) = {cexH1, cexH2} by
    ext ⟨j, hj⟩; fin_cases j <;> first | (simp; done) | exact False.elim (hj (by decide)),
    Finset.sum_pair (by decide : cexH1 ≠ cexH2)]

private lemma cex_sum_U (f : ↥cexU → ℝ) : ∑ k : ↥cexU, f k = f ⟨2, Set.mem_singleton 2⟩ := by
  rw [show (Finset.univ : Finset ↥cexU) = {⟨2, Set.mem_singleton 2⟩} by
    ext ⟨k, hk⟩; fin_cases k <;> first | (simp; done) | exact False.elim (by simp [cexU] at hk),
    Finset.sum_singleton]

private lemma cex_transient (π : Policy (Fin 4) Bool) :
    IsTransientOn (inducedTransition cexP π) cexH := by
  let P := inducedTransition cexP π
  have hP0 : ∀ x : Fin 4, (P x 0).toReal = 0 := fun x ↦ by
    dsimp only [P]; rw [inducedTransition_toReal_eq_sum, Fintype.sum_bool]
    fin_cases x <;> simp [cexP]
  have hP1 : ∀ x : Fin 4, x ≠ 0 → (P x 1).toReal = 0 := fun x hx ↦ by
    dsimp only [P]; rw [inducedTransition_toReal_eq_sum, Fintype.sum_bool]
    fin_cases x <;> first | exact False.elim (hx rfl) | simp [cexP]
  have hcol0 : ∀ (m : ℕ) (i : Fin 4), (transitionMatrix P ^ (m + 1)) i 0 = 0 := fun m i ↦ by
    rw [pow_succ, Matrix.mul_apply]; simp [transitionMatrix_apply, hP0]
  have hcol1 : ∀ (k : ℕ) (i : Fin 4), (transitionMatrix P ^ (k + 2)) i 1 = 0 := fun k i ↦ by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, Matrix.mul_apply, Fin.sum_univ_four, hcol0 k i]
    simp [transitionMatrix_apply, hP1 1 (by decide), hP1 2 (by decide), hP1 3 (by decide)]
  rw [isTransientOn_iff]; intro i _
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null fun k ↦ measure_union_null
    ((measureReal_eq_zero_iff (μ := chainPointLaw P i)).1
      ((chainPointLaw_real_eval_eq_transitionMatrix_pow P (k + 2) i 0).trans (hcol0 (k + 1) i)))
    ((measureReal_eq_zero_iff (μ := chainPointLaw P i)).1
      ((chainPointLaw_real_eval_eq_transitionMatrix_pow P (k + 2) i 1).trans (hcol1 k i))))
  obtain ⟨t, _, htH⟩ := Filter.frequently_atTop.1 hω 2; refine Set.mem_iUnion.2 ⟨t - 2, ?_⟩
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, show t - 2 + 2 = t by omega]
  generalize ω t = y at htH ⊢
  fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (htH (by decide))

private lemma cex_eval (π : Policy (Fin 4) Bool) :
    let α := (π 1 true).toReal
    0 ≤ α ∧ α ≤ 1 ∧ (∀ V : ↥cexH → ℝ, (mdpTabooMatrix cexP cexH π *ᵥ V) cexH1 = (1 / 2) * V cexH2 ∧
      (mdpTabooMatrix cexP cexH π *ᵥ V) cexH2 = 0) ∧
    stageCostVec cexR cexH π cexH1 = 0 ∧ stageCostVec cexR cexH π cexH2 = 10 * α ∧
    forbiddenStepVec cexP cexU cexH π cexH1 = 0 ∧ forbiddenStepVec cexP cexU cexH π cexH2 = 1 - α ∧
    reachAvoidCost cexP cexR cexU cexE π 0 = 5 * α ∧
    safetyFun cexP cexU cexE π 0 = (1 - α) / 2 ∧ safetyFun cexP cexU cexE π 1 = 1 - α := by
  intro α; have hrow1 := sum_policyMatrix_row π 1
  rw [Fintype.sum_bool] at hrow1; simp only [policyMatrix_apply] at hrow1
  have hfalse : (π 1 false).toReal = 1 - α := by linarith
  have hind0 : inducedTransition cexP π 0 = cexHalfPMF := PMF.ext fun y ↦ by
    rw [inducedTransition_apply, PMF.bind_apply]; simp_rw [cexP]
    rw [ENNReal.tsum_mul_right, (π 0).tsum_coe, one_mul]
  have hQmul : ∀ V : ↥cexH → ℝ, (mdpTabooMatrix cexP cexH π *ᵥ V) cexH1 = (1 / 2) * V cexH2 ∧
      (mdpTabooMatrix cexP cexH π *ᵥ V) cexH2 = 0 := fun V ↦ by
    refine ⟨?_, ?_⟩ <;> rw [Matrix.mulVec, dotProduct, cex_sum_H]
    · simp only [mdpTabooMatrix_apply, hind0, cexH1, cexH2, cexHalfPMF_apply]
      norm_num [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [mdpTabooMatrix_apply_sum, mdpTabooMatrix_apply_sum, Fintype.sum_bool, Fintype.sum_bool]
      simp [cexP]
  have hR1 : stageCostVec cexR cexH π cexH1 = 0 := by
    rw [stageCostVec_apply, Fintype.sum_bool]; simp [cexR]
  have hR2 : stageCostVec cexR cexH π cexH2 = 10 * α := by
    rw [stageCostVec_apply, Fintype.sum_bool]; dsimp [cexR, α]; norm_num; ring
  have hK1 : forbiddenStepVec cexP cexU cexH π cexH1 = 0 := by
    rw [forbiddenStepVec_eq_sum, Fintype.sum_bool, cex_sum_U, cex_sum_U]; simp [cexP]
  have hK2 : forbiddenStepVec cexP cexU cexH π cexH2 = 1 - α := by
    rw [forbiddenStepVec_eq_sum, Fintype.sum_bool, cex_sum_U, cex_sum_U]; simp [cexP, hfalse]
  have hT := (cex_transient π).isTabooTransientOn
  have hρUE : ∀ u : Bool, ∀ x ∈ cexU ∪ cexE, cexR u x = 0 := by
    intro u x hx; rcases hx with hx | hx <;> simp_all [cexR]
  have hsol : ∀ (f b : ↥cexH → ℝ), f = mdpTabooMatrix cexP cexH π *ᵥ f + b →
      f cexH2 = b cexH2 ∧ f cexH1 = (1 / 2) * b cexH2 + b cexH1 := fun f b hfb ↦ by
    have h2 := congrFun hfb cexH2; rw [Pi.add_apply, (hQmul f).2, zero_add] at h2
    have h1 := congrFun hfb cexH1; rw [Pi.add_apply, (hQmul f).1, h2] at h1; exact ⟨h2, h1⟩
  obtain ⟨_, hV1⟩ := hsol _ _ (reachAvoidCost_restrict_eq_add_mdpTabooMatrix_mulVec hT hρUE)
  obtain ⟨hS2, hS1⟩ := hsol _ _ (lemma_matrixSafety_of_isTabooTransientOn cexP
    (Set.disjoint_singleton.2 (by decide)) π hT).2.1
  rw [hR2, hR1] at hV1; rw [hK2] at hS2; rw [hK2, hK1] at hS1
  exact ⟨ENNReal.toReal_nonneg, by linarith [ENNReal.toReal_nonneg (a := π 1 false)],
    hQmul, hR1, hR2, hK1, hK2, by dsimp at hV1; linarith, by dsimp at hS1; linarith, hS2⟩

private lemma cex_lp_witness_and_bound :
    (∃ lW mW : ↥cexH → ℝ, (∀ j, 0 ≤ lW j) ∧ (∀ j, 0 ≤ mW j) ∧
      (∀ π : Policy (Fin 4) Bool, mdpLaplacian cexP cexH π *ᵥ lW ≤
        stageCostVec cexR cexH π + hadamardProd (forbiddenStepVec cexP cexU cexH π) mW) ∧
      lW cexH1 - (1 / 2 : ℝ) * mW cexH1 = 5) ∧
    ∀ (l lmb : ↥cexH → ℝ), (∀ j, 0 ≤ lmb j) →
      (∀ d : Fin 4 → Bool, mdpLaplacian cexP cexH (purePolicy d) *ᵥ l ≤ stageCostVec cexR cexH
        (purePolicy d) + hadamardProd (forbiddenStepVec cexP cexU cexH (purePolicy d)) lmb) →
      l cexH1 - (1 / 2 : ℝ) * lmb cexH1 ≤ 5 := by
  let lW : ↥cexH → ℝ := fun j ↦ if j = cexH1 then 5 else 10
  let mW : ↥cexH → ℝ := fun j ↦ if j = cexH1 then 0 else 10
  refine ⟨⟨lW, mW, fun j ↦ by dsimp only [lW]; split_ifs <;> norm_num,
    fun j ↦ by dsimp only [mW]; split_ifs <;> norm_num, fun π j ↦ ?_, by norm_num [lW, mW]⟩,
    fun l lmb hlmb hd_le ↦ ?_⟩
  · obtain ⟨_, _, hQ, hR1, hR2, hK1, hK2, _, _, _⟩ := cex_eval π
    have hj : j = cexH1 ∨ j = cexH2 := by
      rcases j with ⟨j, hj⟩; fin_cases j <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hj (by decide))
    rcases hj with rfl | rfl
    · rw [mdpLaplacian_mulVec, Pi.sub_apply, (hQ _).1, Pi.add_apply, hadamardProd_apply, hR1, hK1]
      norm_num [lW, mW, show cexH2 ≠ cexH1 by decide]
    · rw [mdpLaplacian_mulVec, Pi.sub_apply, (hQ _).2, sub_zero, Pi.add_apply, hadamardProd_apply,
        hR2, hK2]; simp only [lW, mW, show cexH2 ≠ cexH1 by decide, ↓reduceIte]; linarith
  · let dSafe : Fin 4 → Bool := fun _ ↦ true
    obtain ⟨_, _, hQ, hR1, hR2, hK1, hK2, _, _, _⟩ := cex_eval (purePolicy dSafe)
    have hα1 : (purePolicy dSafe 1 true).toReal = 1 := by simp [dSafe]
    have hc1 := hd_le dSafe cexH1; have hc2 := hd_le dSafe cexH2
    rw [mdpLaplacian_mulVec, Pi.sub_apply, (hQ l).1, Pi.add_apply, hadamardProd_apply, hR1,
      hK1] at hc1
    rw [mdpLaplacian_mulVec, Pi.sub_apply, (hQ l).2, sub_zero, Pi.add_apply, hadamardProd_apply,
      hR2, hK2, hα1] at hc2; linarith [hlmb cexH1]

/-- Concrete 4-state, 2-action reach-avoid counterexample establishing a strict duality gap
`hadamardDualOpt(h₁) = 0 < 5 / 2 = constrainedOptimalValue(h₁)` for uniform safety
(`\label{Thm.ConstraintOptimisation}`), unboundedness of the vector-multiplier Bellman supremum
(`\label{Eq.SaddleBellman}`), and `5 ≠ 5 / 2` for the vector-`λ` LP (`\label{Subsection.LP}`). -/
theorem discrepancy_thm1_cor1_lp_hadamard_counterexample :
    ∃ (P_c : Fin 4 → Bool → PMF (Fin 4)) (ρ : Bool → Fin 4 → ℝ),
      let U_forb : Set (Fin 4) := {2}; let E : Set (Fin 4) := {3}
      let H : Set (Fin 4) := (U_forb ∪ E)ᶜ; let h₁ : ↥H := ⟨0, by decide⟩
      Disjoint U_forb E ∧ (∀ x ∈ U_forb, ∀ u : Bool, P_c x u = PMF.pure x) ∧
      (∀ x ∈ E, ∀ u : Bool, P_c x u = PMF.pure x) ∧ (∀ u x, 0 ≤ ρ u x) ∧
      (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∀ π : Policy (Fin 4) Bool, IsTransientOn (inducedTransition P_c π) H) ∧
      (safePolicies P_c U_forb E (1 / 2)).Nonempty ∧ (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
      constrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 = 5 / 2 ∧
      hadamardDualOpt P_c ρ U_forb E (1 / 2) h₁ = 0 ∧
      (∀ V : ↥H → ℝ, ¬ BddAbove (Set.range fun lmb : {f : ↥H → ℝ // ∀ j, 0 ≤ f j} ↦
        ⨅ π : Policy (Fin 4) Bool, (mdpTabooMatrix P_c H π *ᵥ V + stageCostVec ρ H π +
          hadamardProd (forbiddenStepVec P_c U_forb H π) lmb.1 -
          (1 / 2 : ℝ) • (mdpLaplacian P_c H π *ᵥ lmb.1)) h₁)) ∧
      (let VStar : ↥H → ℝ := fun j ↦ constrainedOptimalValue P_c ρ U_forb E (1 / 2) j.1
       let lmb12 : ↥H → ℝ := fun j ↦ if j.1 = 1 then 12 else 0
       VStar h₁ < ⨅ π : Policy (Fin 4) Bool, (mdpTabooMatrix P_c H π *ᵥ VStar +
         stageCostVec ρ H π + hadamardProd (forbiddenStepVec P_c U_forb H π) lmb12 -
         (1 / 2 : ℝ) • (mdpLaplacian P_c H π *ᵥ lmb12)) h₁) ∧
      sSup {val : ℝ | ∃ (l lmb : ↥H → ℝ), (∀ j, 0 ≤ l j) ∧ (∀ j, 0 ≤ lmb j) ∧
        (∀ π : Policy (Fin 4) Bool, mdpLaplacian P_c H π *ᵥ l ≤
          stageCostVec ρ H π + hadamardProd (forbiddenStepVec P_c U_forb H π) lmb) ∧
        l h₁ - (1 / 2 : ℝ) * lmb h₁ = val} = 5 ∧
      sSup {val : ℝ | ∃ (l lmb : ↥H → ℝ), (∀ j, 0 ≤ l j) ∧ (∀ j, 0 ≤ lmb j) ∧
        (∀ d : Fin 4 → Bool, mdpLaplacian P_c H (purePolicy d) *ᵥ l ≤ stageCostVec ρ H
          (purePolicy d) + hadamardProd (forbiddenStepVec P_c U_forb H (purePolicy d)) lmb) ∧
        l h₁ - (1 / 2 : ℝ) * lmb h₁ = val} = 5 := by
  have hUE : Disjoint cexU cexE := Set.disjoint_singleton.2 (by decide)
  have hρ : ∀ u x, 0 ≤ cexR u x := fun u x ↦ by dsimp [cexR]; split_ifs <;> norm_num
  have hρUE : ∀ u, ∀ x ∈ cexU ∪ cexE, cexR u x = 0 := by
    intro u x hx; rcases hx with hx | hx <;> simp_all [cexR]
  let πHalf : Policy (Fin 4) Bool := fun _ ↦ ⟨fun _ ↦ ENNReal.ofReal (1 / 2), by
    have h1 := hasSum_fintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2))
    rwa [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one] at h1⟩
  have hπHalf_α : (πHalf 1 true).toReal = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hπHalf_safe : πHalf ∈ safePolicies cexP cexU cexE (1 / 2) := by
    rw [mem_safePolicies_iff]; intro x hx
    obtain ⟨_, _, _, _, _, _, _, _, hS0, hS1⟩ := cex_eval πHalf; fin_cases x
    · change safetyFun cexP cexU cexE πHalf 0 ≤ 1 / 2; linarith
    · change safetyFun cexP cexU cexE πHalf 1 ≤ 1 / 2; linarith
    · exact False.elim (hx (by decide))
    · exact False.elim (hx (by decide))
  have hsafe_ne : (safePolicies cexP cexU cexE (1 / 2)).Nonempty := ⟨πHalf, hπHalf_safe⟩
  have hV_opt : constrainedOptimalValue cexP cexR cexU cexE (1 / 2) 0 = 5 / 2 := by
    have : Nonempty ↥(safePolicies cexP cexU cexE (1 / 2)) := hsafe_ne.to_subtype
    have hbd : BddBelow (Set.range fun π : ↥(safePolicies cexP cexU cexE (1 / 2)) ↦
        reachAvoidCost cexP cexR cexU cexE π.1 0) :=
      ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg cexP hρ cexU cexE π.1 0⟩
    rw [constrainedOptimalValue_def]
    refine le_antisymm ((ciInf_le hbd ⟨πHalf, hπHalf_safe⟩).trans_eq ?_) (le_ciInf fun π ↦ ?_)
    · obtain ⟨_, _, _, _, _, _, _, hV0, _, _⟩ := cex_eval πHalf; linarith
    · obtain ⟨_, _, _, _, _, _, _, hV0, _, hS1⟩ := cex_eval π.1
      linarith [(mem_safePolicies_iff _ _ _ _ _).1 π.2 1 cexH2.2]
  have : Nonempty (Policy (Fin 4) Bool) := ⟨purePolicy fun _ ↦ true⟩
  have hcor1_inf : ∀ (V lmb : ↥cexH → ℝ), (⨅ π : Policy (Fin 4) Bool,
      (mdpTabooMatrix cexP cexH π *ᵥ V + stageCostVec cexR cexH π +
        hadamardProd (forbiddenStepVec cexP cexU cexH π) lmb -
        (1 / 2 : ℝ) • (mdpLaplacian cexP cexH π *ᵥ lmb)) cexH1) =
      (1 / 2) * V cexH2 - (1 / 2) * lmb cexH1 + (1 / 4) * lmb cexH2 := fun V lmb ↦
    (iInf_congr fun π ↦ by
      obtain ⟨_, _, hQ, hR1, _, hK1, _, _, _, _⟩ := cex_eval π
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hadamardProd_apply,
        mdpLaplacian_mulVec, Pi.sub_apply, (hQ V).1, (hQ lmb).1, hR1, hK1]; ring).trans ciInf_const
  obtain ⟨⟨lW, mW, hlW, hmW, hwit_all, hval5⟩, hub_pure⟩ := cex_lp_witness_and_bound
  refine ⟨cexP, cexR, hUE, fun x hx u ↦ by rw [Set.mem_singleton_iff.1 hx]; rfl,
    fun x hx u ↦ by rw [Set.mem_singleton_iff.1 hx]; rfl, hρ, hρUE, cex_transient, hsafe_ne,
    ⟨by norm_num, by norm_num⟩, hV_opt, ?_, ?_, ?_, ?_, ?_⟩
  · let πFast : Policy (Fin 4) Bool := purePolicy fun _ ↦ false
    have hFast_α : (πFast 1 true).toReal = 0 := by simp [πFast]
    obtain ⟨_, _, _, _, _, _, _, hV0, hS0, _⟩ := cex_eval πFast
    have hFast_mem : πFast ∈ singleStateSafePolicies cexP cexU cexE (1 / 2) 0 :=
      (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 (by linarith)
    have hbd : BddBelow (Set.range fun π : ↥(singleStateSafePolicies cexP cexU cexE (1 / 2) 0) ↦
        reachAvoidCost cexP cexR cexU cexE π.1 0) :=
      ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg cexP hρ cexU cexE π.1 0⟩
    rw [(thm_singleState_strongDuality cexP cexR hUE (1 / 2) cexH1
      (fun d ↦ (cex_transient (purePolicy d)).isTabooTransientOn) hρUE ⟨πFast, by linarith⟩).2,
      singleStateConstrainedValue_def]
    have : Nonempty ↥(singleStateSafePolicies cexP cexU cexE (1 / 2) 0) := ⟨⟨πFast, hFast_mem⟩⟩
    exact le_antisymm ((ciInf_le hbd ⟨πFast, hFast_mem⟩).trans_eq (by linarith))
      (le_ciInf fun π ↦ reachAvoidCost_nonneg cexP hρ _ _ π.1 0)
  · intro V ⟨B, hB⟩; let M : ℝ := 4 * |B - (1 / 2) * V cexH2| + 4
    let lmbM : {f : ↥cexH → ℝ // ∀ j, 0 ≤ f j} :=
      ⟨fun j ↦ if j = cexH2 then M else 0, fun j ↦ by dsimp only; split_ifs <;> positivity⟩
    have hle := hB ⟨lmbM, rfl⟩; dsimp only at hle
    rw [hcor1_inf, show lmbM.1 cexH1 = 0 by simp [lmbM, show cexH1 ≠ cexH2 by decide],
      show lmbM.1 cexH2 = M by simp [lmbM]] at hle
    dsimp only [M] at hle; linarith [le_abs_self (B - (1 / 2) * V cexH2)]
  · dsimp only; rw [hcor1_inf]
    have hV2_nn : 0 ≤ constrainedOptimalValue cexP cexR cexU cexE (1 / 2) 1 := by
      have : Nonempty ↥(safePolicies cexP cexU cexE (1 / 2)) := hsafe_ne.to_subtype
      rw [constrainedOptimalValue_def]; exact le_ciInf fun π ↦ reachAvoidCost_nonneg cexP hρ _ _ _ _
    rw [show constrainedOptimalValue cexP cexR cexU cexE (1 / 2) cexH1.1 = 5 / 2 from hV_opt]
    norm_num [cexH1, cexH2]; linarith
  · refine le_antisymm (csSup_le ⟨5, lW, mW, hlW, hmW, hwit_all, hval5⟩ ?_)
      (le_csSup ⟨5, ?_⟩ ⟨lW, mW, hlW, hmW, hwit_all, hval5⟩) <;>
      · rintro val ⟨l, lmb, _, hlmb, hall, rfl⟩; exact hub_pure l lmb hlmb fun d ↦ hall _
  · refine le_antisymm (csSup_le ⟨5, lW, mW, hlW, hmW, fun d ↦ hwit_all _, hval5⟩ ?_)
      (le_csSup ⟨5, ?_⟩ ⟨lW, mW, hlW, hmW, fun d ↦ hwit_all _, hval5⟩) <;>
      · rintro val ⟨l, lmb, _, hlmb, hpure, rfl⟩; exact hub_pure l lmb hlmb hpure

private theorem ennreal_hasSum_toReal_cd {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

private def fin3DualityEps (u : ℕ) : ℝ := if u = 0 then 0 else 1 / (2 * ((u : ℝ) + 2))

private def fin3DualityPMF (u : ℕ) : PMF (Fin 3) :=
  ⟨fun y ↦ if y = 1 then ENNReal.ofReal (1 / 2 + fin3DualityEps u) else
      if y = 2 then ENNReal.ofReal (1 / 2 - fin3DualityEps u) else 0, by
    have he0 : 0 ≤ fin3DualityEps u := by dsimp [fin3DualityEps]; split_ifs <;> positivity
    have he1 : fin3DualityEps u ≤ 1 / 6 := by
      dsimp [fin3DualityEps]; split_ifs with hu
      · norm_num
      · have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hu)
        exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).2
          (by linarith)
    have hsum : (∑ y : Fin 3, if y = 1 then ENNReal.ofReal (1 / 2 + fin3DualityEps u) else
        if y = 2 then ENNReal.ofReal (1 / 2 - fin3DualityEps u) else 0) = 1 := by
      rw [Fin.sum_univ_three]; simp only [Fin.reduceEq, ↓reduceIte, zero_add]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num
    simpa only [hsum] using hasSum_fintype
      (fun y : Fin 3 ↦ if y = 1 then ENNReal.ofReal (1 / 2 + fin3DualityEps u) else
        if y = 2 then ENNReal.ofReal (1 / 2 - fin3DualityEps u) else 0)⟩

@[simp] private lemma fin3DualityPMF_apply (u : ℕ) (y : Fin 3) :
    fin3DualityPMF u y = if y = 1 then ENNReal.ofReal (1 / 2 + fin3DualityEps u) else
      if y = 2 then ENNReal.ofReal (1 / 2 - fin3DualityEps u) else 0 := rfl

private def fin3DualityP : Fin 3 → ℕ → PMF (Fin 3)
  | 0, u => fin3DualityPMF u
  | 1, _ => PMF.pure 1
  | 2, _ => PMF.pure 2

private lemma fin3Duality_eval :
    let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}
    let H : Set (Fin 3) := (U_forb ∪ E)ᶜ; let h₀ : ↥H := ⟨0, by decide⟩
    (∀ j : ↥H, j = h₀) ∧
    (∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition fin3DualityP π) H) ∧
    (∀ (r : ℕ → Fin 3 → ℝ), (∃ C : ℝ, ∀ u x, |r u x| ≤ C) →
      (∀ u, ∀ x ∈ U_forb ∪ E, r u x = 0) → ∀ π : Policy (Fin 3) ℕ,
      reachAvoidCost fin3DualityP r U_forb E π 0 = ∑' u : ℕ, (π 0 u).toReal * r u 0) ∧
    (∀ π : Policy (Fin 3) ℕ, safetyFun fin3DualityP U_forb E π 0 =
      1 / 2 + ∑' n : ℕ, (π 0 (n + 1)).toReal * (1 / (2 * ((n : ℝ) + 3)))) := by
  classical
  let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}
  let H : Set (Fin 3) := (U_forb ∪ E)ᶜ; let h₀ : ↥H := ⟨0, by decide⟩
  have hUE : Disjoint U_forb E := Set.disjoint_singleton.2 (by decide)
  have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by fin_cases z <;> simp
  have hh₀_uniq : ∀ j : ↥H, j = h₀ := fun j ↦ by
    rcases hfin3 j.1 with h | h | h
    · exact Subtype.ext h
    · exact False.elim (j.2 (Set.mem_union_left E (by simpa [U_forb] using h)))
    · exact False.elim (j.2 (Set.mem_union_right U_forb (by simpa [E] using h)))
  have hP0_zero : ∀ (π : Policy (Fin 3) ℕ) (y : Fin 3),
      (inducedTransition fin3DualityP π y 0).toReal = 0 := fun π y ↦ by
    rw [inducedTransition_toReal_eq_tsum]
    refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    fin_cases y <;> simp [fin3DualityP, PMF.pure_apply]
  have hnull_succ : ∀ (π : Policy (Fin 3) ℕ) (x : Fin 3) (t : ℕ),
      chainPointLaw (inducedTransition fin3DualityP π) x {w | w (t + 1) = 0} = 0 :=
    fun π x t ↦ by
      rw [chainPointLaw_def, ← Set.univ_inter {w : ℕ → Fin 3 | w (t + 1) = 0},
        chainLaw_inter_eval_succ (Measure.dirac x) _ (t := t) MeasurableSet.univ 0]
      refine tsum_eq_zero_iff.2 fun y ↦ ?_
      have hy0 : inducedTransition fin3DualityP π y 0 = 0 :=
        ((@ENNReal.toReal_eq_zero_iff _).1 (hP0_zero π y)).resolve_right (PMF.apply_ne_top _ _)
      rw [hy0, mul_zero]
  have hTrans : ∀ π : Policy (Fin 3) ℕ,
      IsTransientOn (inducedTransition fin3DualityP π) H := fun π ↦ by
    rw [isTransientOn_iff]; intro x _
    have hsub : {w : ℕ → Fin 3 | ∃ᶠ t in atTop, w t ∈ H} ⊆
        ⋃ t : ℕ, {w : ℕ → Fin 3 | w (t + 1) = 0} := by
      intro w hw; obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1; refine Set.mem_iUnion.2 ⟨m, ?_⟩
      change w (m + 1) = 0; rcases hfin3 (w (m + 1)) with h | h | h
      · exact h
      · exact False.elim (htH (Set.mem_union_left E (by simpa [U_forb, Nat.add_comm] using h)))
      · exact False.elim (htH (Set.mem_union_right U_forb (by simpa [E, Nat.add_comm] using h)))
    exact measure_mono_null hsub (measure_iUnion_null fun t ↦ hnull_succ π x t)
  have hsum_lt : ∀ (π : Policy (Fin 3) ℕ) (i : ↥H), Summable fun t : ℕ ↦
      (chainPointLaw (inducedTransition fin3DualityP π) i.1).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun π i ↦ by
    refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.1 ht)
    have hsub : {w : ℕ → Fin 3 | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} ⊆
        {w : ℕ → Fin 3 | w 1 = 0} := fun w hw ↦ by
      have hnot := lt_firstHitTime_iff.1 hw 1 (by omega)
      change w 1 = 0; rcases hfin3 (w 1) with h | h | h
      · exact h
      · exact False.elim (hnot (Set.mem_union_left E (by simpa [U_forb] using h)))
      · exact False.elim (hnot (Set.mem_union_right U_forb (by simpa [E] using h)))
    rw [measureReal_def, measure_mono_null hsub (hnull_succ π i.1 0), ENNReal.toReal_zero]
  have hG : ∀ π : Policy (Fin 3) ℕ, mdpGreenKernel fin3DualityP H π h₀ h₀ = 1 := fun π ↦ by
    rw [mdpGreenKernel_def, greenKernel_def, tsum_eq_single 0 fun t ht ↦ ?_]
    · rw [tabooKernelPow_zero]; simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht; rw [tabooKernelPow_succ_right]
      exact (tsum_congr fun m ↦ by rw [hP0_zero π m.1, mul_zero]).trans tsum_zero
  refine ⟨hh₀_uniq, hTrans, fun r hr_bd hr_UE π ↦ ?_, fun π ↦ ?_⟩
  · rw [reachAvoidCost_def, show (0 : Fin 3) = h₀.1 from rfl,
      stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt _ hr_bd hr_UE π (hsum_lt π) h₀,
      tsum_eq_single h₀ fun j hj ↦ False.elim (hj (hh₀_uniq j)), hG π, one_mul,
      stageCostKernel_apply]
  · have hK : forbiddenStepVec fin3DualityP U_forb H π h₀ =
        ∑' u : ℕ, (π 0 u).toReal * (1 / 2 + fin3DualityEps u) := by
      rw [forbiddenStepVec_apply]; refine tsum_congr fun u ↦ ?_
      rw [policyMatrix_apply, tsum_eq_single ⟨1, Set.mem_singleton 1⟩ fun k hk ↦
        False.elim (hk (Subtype.ext (Set.mem_singleton_iff.1 k.2)))]
      have he0 : 0 ≤ fin3DualityEps u := by dsimp [fin3DualityEps]; split_ifs <;> positivity
      change (π 0 u).toReal * (fin3DualityPMF u 1).toReal = _
      rw [fin3DualityPMF_apply]; simp only [↓reduceIte]; rw [ENNReal.toReal_ofReal (by linarith)]
    change safetyFun fin3DualityP U_forb E π h₀.1 = _
    rw [safetyFun_eq_tsum_mdpGreenKernel _ hUE π h₀,
      tsum_eq_single h₀ fun j hj ↦ False.elim (hj (hh₀_uniq j)), hG π, one_mul, hK]
    have hsπ : Summable fun u : ℕ ↦ (π 0 u).toReal := by
      simpa [policyMatrix_apply] using summable_policyMatrix_row π 0
    have hs2 : Summable fun u : ℕ ↦ (π 0 u).toReal * fin3DualityEps u :=
      hsπ.of_nonneg_of_le (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (by
          dsimp [fin3DualityEps]; split_ifs <;> positivity))
        fun u ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
          dsimp [fin3DualityEps]; split_ifs with hu
          · norm_num
          · rw [div_le_one (by positivity)]; linarith)
    rw [tsum_congr fun u ↦ mul_add _ _ _, (hsπ.mul_right _).tsum_add hs2, tsum_mul_right,
      show (∑' u : ℕ, (π 0 u).toReal) = 1 by
        simpa [policyMatrix_apply] using sum_policyMatrix_row_tsum π 0,
      one_mul, hs2.tsum_eq_zero_add]
    simp only [fin3DualityEps, ↓reduceIte, mul_zero, zero_add]
    congr 1; refine tsum_congr fun n ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]; ring

private def natHalfLadderPMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = n + 2 then ENNReal.ofReal (1 / 2) else 0) +
      if y = 0 then ENNReal.ofReal (1 / 2) else 0, by
    have hone : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact hone ▸ (hasSum_ite_eq _ _).add (hasSum_ite_eq _ _)⟩

private def natLadderP : ℕ → Unit → PMF ℕ :=
  fun x _ ↦ if x = 0 then PMF.pure 0 else natHalfLadderPMF (x - 1)

private lemma natHalfLadder_tabooKernelPow (P : ℕ → PMF ℕ)
    (hstep : ∀ n : ℕ, P (n + 1) = natHalfLadderPMF n) :
    let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H := (U_forb ∪ E)ᶜ
    ∀ (t a : ℕ) (j : ↥H), tabooKernelPow P H t ⟨a + 1, by simp [H, U_forb, E]⟩ j =
      if j.1 = a + 1 + t then (1 / 2 : ℝ) ^ t else 0 := by
  intro U_forb E H t; induction t with
  | zero =>
    intro a j; rw [tabooKernelPow_zero]
    by_cases hja : j.1 = a + 1
    · have hj : (⟨a + 1, by simp [H, U_forb, E]⟩ : ↥H) = j := Subtype.ext hja.symm
      subst hj; simp
    · have hj : (⟨a + 1, by simp [H, U_forb, E]⟩ : ↥H) ≠ j :=
        fun h ↦ hja (congrArg Subtype.val h).symm
      simp [hj, hja]
  | succ t ih =>
    intro a j; rw [tabooKernelPow_succ_left]
    have hsingle : ∀ m : ↥H, m ≠ ⟨a + 2, by simp [H, U_forb, E]⟩ →
        (P (a + 1) m.1).toReal * tabooKernelPow P H t m j = 0 := fun m hm ↦ by
      have hm0 : m.1 ≠ 0 := by simpa [H, U_forb, E] using m.2
      have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
      have hz : natHalfLadderPMF a m.1 = 0 := by
        dsimp only [natHalfLadderPMF, DFunLike.coe]; simp [hma, hm0]
      rw [hstep a, hz, ENNReal.toReal_zero, zero_mul]
    have hsuc : natHalfLadderPMF a (a + 2) = ENNReal.ofReal (1 / 2) := by
      dsimp only [natHalfLadderPMF, DFunLike.coe]; simp
    rw [tsum_eq_single ⟨a + 2, by simp [H, U_forb, E]⟩ hsingle, hstep a, hsuc,
      ENNReal.toReal_ofReal (by norm_num), ih (a + 1) j]
    by_cases hja : j.1 = a + 1 + (t + 1)
    · have hja' : a + 1 + (t + 1) = a + 1 + 1 + t := by omega
      simp [hja, ← hja', pow_succ']
    · have hja' : j.1 ≠ a + 1 + 1 + t := by omega
      simp [hja, hja']

private lemma natLadder_eval :
    let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H : Set ℕ := (U_forb ∪ E)ᶜ
    let ρ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else 1
    (∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition natLadderP π) H ∧
      ∀ i : ↥H, Summable (mdpGreenKernel natLadderP H π i)) ∧
    (∀ (π : Policy ℕ Unit) (j : ↥H), reachAvoidCost natLadderP ρ U_forb E π j.1 = 2) := by
  classical
  let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H : Set ℕ := (U_forb ∪ E)ᶜ
  let ρ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else 1
  have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C := ⟨1, fun _ x ↦ by dsimp [ρ]; split_ifs <;> norm_num⟩
  have hρ_UE : ∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0 := fun _ x hx ↦ by
    have : x = 0 := by simpa [U_forb, E] using hx
    subst this; simp [ρ]
  have hP0 : ∀ π : Policy ℕ Unit, inducedTransition natLadderP π 0 = PMF.pure 0 := fun π ↦ by
    have hπ0 : π 0 () = 1 := by simpa [tsum_fintype] using (π 0).tsum_coe
    ext y; rw [inducedTransition_apply, PMF.bind_apply]; simp [natLadderP, tsum_fintype, hπ0]
  have hPn : ∀ (π : Policy ℕ Unit) (n : ℕ),
      inducedTransition natLadderP π (n + 1) = natHalfLadderPMF n := fun π n ↦ by
    have hπn : π (n + 1) () = 1 := by simpa [tsum_fintype] using (π (n + 1)).tsum_coe
    ext y; rw [inducedTransition_apply, PMF.bind_apply]; simp [natLadderP, tsum_fintype, hπn]
  have hTab : ∀ (π : Policy ℕ Unit) (t a : ℕ) (j : ↥H),
      tabooKernelPow (inducedTransition natLadderP π) H t ⟨a + 1, by simp [H, U_forb, E]⟩ j =
        if j.1 = a + 1 + t then (1 / 2 : ℝ) ^ t else 0 := fun π ↦
    natHalfLadder_tabooKernelPow (inducedTransition natLadderP π) (hPn π)
  have hprob_lt : ∀ (π : Policy ℕ Unit) (a t : ℕ),
      (chainPointLaw (inducedTransition natLadderP π) (a + 1)).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = (1 / 2 : ℝ) ^ t := fun π a t ↦ by
    let S : ↥H → Set (ℕ → ℕ) :=
      fun j ↦ {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w ∧ w t = j.1}
    have hdisj : Pairwise (Disjoint on S) := fun _ _ hab ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
    have hmeas : ∀ j : ↥H, MeasurableSet (S j) := fun j ↦
      ((pathFiltration ℕ).le t _ ((isStoppingTime_firstHitTime _).measurableSet_gt t)).inter
        ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
    have hun : {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = ⋃ j : ↥H, S j := by
      ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨⟨w t, lt_firstHitTime_iff.1 h t le_rfl⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hne : ∑' j : ↥H, chainPointLaw (inducedTransition natLadderP π) (a + 1) (S j) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
    have hhas := ennreal_hasSum_toReal_cd hne
    have hterm : ∀ j : ↥H,
        (chainPointLaw (inducedTransition natLadderP π) (a + 1) (S j)).toReal =
          tabooKernelPow (inducedTransition natLadderP π) H t
            ⟨a + 1, by simp [H, U_forb, E]⟩ j := fun j ↦ by
      rw [tabooKernelPow_def, measureReal_def]; congr 2; ext w
      simp only [S, Set.mem_ofPred_eq, lt_firstHitTime_iff, H, Set.mem_compl_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
      exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
    simp_rw [hterm] at hhas; rw [measureReal_def, hun, measure_iUnion hdisj hmeas, ← hhas.tsum_eq]
    simp_rw [hTab π t a]
    rw [tsum_eq_single ⟨a + 1 + t, by simp [H, U_forb, E]⟩ fun j hj ↦
      ite_eq_right (fun h ↦ hj (Subtype.ext h))]
    simp
  have hae_stay : ∀ (π : Policy ℕ Unit) (x : ℕ),
      ∀ᵐ w ∂chainPointLaw (inducedTransition natLadderP π) x,
        ∀ s m : ℕ, w s = 0 → w (s + m) = 0 := fun π x ↦ by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro m
    suffices h : chainPointLaw (inducedTransition natLadderP π) x
        {w | w s = 0 ∧ w (s + m) ≠ 0} = 0 by simpa [ae_iff, not_imp] using h
    induction m with
    | zero => simp
    | succ m ih =>
      let B : Set (ℕ → ℕ) := {w | w s = 0 ∧ w (s + m) = 0}
      have hB : MeasurableSet[pathFiltration ℕ (s + m)] B :=
        ((pathFiltration ℕ).mono (Nat.le_add_right s m) _
          ((adapted_coord ℕ s) (measurableSet_singleton 0))).inter
          ((adapted_coord ℕ (s + m)) (measurableSet_singleton 0))
      have hsub : {w : ℕ → ℕ | w s = 0 ∧ w (s + (m + 1)) ≠ 0} ⊆
          {w | w s = 0 ∧ w (s + m) ≠ 0} ∪
            ⋃ j : {j : ℕ // j ≠ 0}, B ∩ {w | w (s + m + 1) = j.1} := by
        intro w hw; by_cases hsm : w (s + m) = 0
        · exact Or.inr (Set.mem_iUnion.2 ⟨⟨w (s + m + 1), hw.2⟩, ⟨hw.1, hsm⟩, rfl⟩)
        · exact Or.inl ⟨hw.1, hsm⟩
      refine measure_mono_null hsub (measure_union_null ih (measure_iUnion_null fun j ↦ ?_))
      rw [chainPointLaw_def, chainLaw_inter_eval_succ _ (inducedTransition natLadderP π) hB j.1]
      refine tsum_eq_zero_iff.2 fun y ↦ ?_
      by_cases hy : y = 0
      · subst hy; rw [hP0 π, PMF.pure_apply]; simp only [j.2, ↓reduceIte, mul_zero]
      · have hemp : B ∩ {w | w (s + m) = y} = ∅ := by
          ext w; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 h2; exact hy (h2.symm.trans h1.2)
        rw [hemp, measure_empty, zero_mul]
  have hTrans : ∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition natLadderP π) H ∧
      ∀ i : ↥H, Summable (mdpGreenKernel natLadderP H π i) := fun π ↦ by
    have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition natLadderP π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun i ↦ by
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa [H, U_forb, E] using i.2)
      rw [show (fun t : ℕ ↦ (chainPointLaw (inducedTransition natLadderP π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w}) = fun t ↦ (1 / 2 : ℝ) ^ t from
        funext fun t ↦ by rw [ha, hprob_lt π a t]]
      exact summable_geometric_two
    have hTT : IsTabooTransientOn (inducedTransition natLadderP π) H := by
      rw [isTabooTransientOn_iff]; intro x hx
      have hlim := (hsum_lt ⟨x, hx⟩).tendsto_atTop_zero
      have hle : ∀ t : ℕ, (chainPointLaw (inducedTransition natLadderP π) x).real
          {w | ∀ s : ℕ, w s ∈ H} ≤ (chainPointLaw (inducedTransition natLadderP π) x).real
          {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun t ↦
        measureReal_mono fun w hw ↦ lt_firstHitTime_iff.2 fun s _ ↦ hw s
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
        (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) measureReal_nonneg)
    refine ⟨?_, fun i ↦ (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime
        natLadderP π hTT i).2 (hsum_lt i)⟩
    rw [isTransientOn_iff]; intro x _
    have hsub : {w : ℕ → ℕ | ∃ᶠ t in atTop, w t ∈ H} ⊆
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} ∪ {w | ¬∀ s m : ℕ, w s = 0 → w (s + m) = 0} := by
      intro w hw; by_cases hstay : ∀ s m : ℕ, w s = 0 → w (s + m) = 0
      · by_cases hs0 : ∃ s : ℕ, w s = 0
        · obtain ⟨s, hs⟩ := hs0
          obtain ⟨t, hts, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw s
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hts
          exact False.elim (htH (by simp [U_forb, E, hstay s m hs]))
        · exact Or.inl ⟨0, fun t _ hUE ↦ hs0 ⟨t, by simpa [U_forb, E] using hUE⟩⟩
      · exact Or.inr hstay
    have hstay_null : chainPointLaw (inducedTransition natLadderP π) x
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} = 0 := by
      have hun_sub : {w : ℕ → ℕ | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} ⊆ ⋃ s : ℕ, ⋃ j : ↥H,
          {w | w s = j.1} ∩ {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ H}} := by
        rintro w ⟨s, hs⟩
        refine Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨⟨w s, hs s le_rfl⟩, rfl, fun t ↦ ?_⟩⟩
        rw [pathShift_apply]; exact hs (t + s) (Nat.le_add_left s t)
      refine measure_mono_null hun_sub (measure_iUnion_null fun s ↦ measure_iUnion_null fun j ↦ ?_)
      have hBm : MeasurableSet {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ H} := by
        rw [show {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ H} = ⋂ t : ℕ, (fun f : ℕ → ℕ ↦ f t) ⁻¹' H by
          ext u; simp]
        exact MeasurableSet.iInter fun t ↦
          (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply t)
      change chainPointLaw (inducedTransition natLadderP π) x
        ((fun (t : ℕ) (ω : ℕ → ℕ) ↦ ω t) s ⁻¹' {j.1} ∩
          {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ H}}) = 0
      rw [chainPointLaw_inter_shift_pow (inducedTransition natLadderP π) x j.1
        ((adapted_coord ℕ s) (measurableSet_singleton j.1)) (fun _ h ↦ h) hBm,
        (isTabooTransientOn_iff _ _).1 hTT j.1 j.2, mul_zero]
    exact measure_mono_null hsub (measure_union_null hstay_null (ae_iff.1 (hae_stay π x)))
  refine ⟨hTrans, fun π j ↦ ?_⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa [H, U_forb, E] using j.2)
  have hj : j = ⟨a + 1, by simp⟩ := Subtype.ext ha; subst hj
  rw [reachAvoidCost_def, stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt natLadderP hρ_bd
    hρ_UE π (fun i ↦ (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime natLadderP π
      (hTrans π).1.isTabooTransientOn i).1 ((hTrans π).2 i))]
  have hG : ∀ b : ℕ, mdpGreenKernel natLadderP H π ⟨a + 1, by simp [H, U_forb, E]⟩
      ⟨b + 1, by simp [H, U_forb, E]⟩ = if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0 := fun b ↦ by
    rw [mdpGreenKernel_def, greenKernel_def]; simp_rw [hTab π _ a ⟨b + 1, by simp [H, U_forb, E]⟩]
    by_cases hab : a ≤ b
    · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hab)), tsum_eq_single (b - a) fun t ht ↦ ?_]
      · simp [show b + 1 = a + 1 + (b - a) by omega]
      · simp [show b + 1 ≠ a + 1 + t by omega]
    · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hab h))]
      exact (tsum_congr fun t ↦ by simp [show b + 1 ≠ a + 1 + t by omega]).trans tsum_zero
  let e : ℕ ≃ ↥H := ⟨fun b ↦ ⟨b + 1, by simp [H, U_forb, E]⟩, fun y ↦ y.1 - 1,
    fun _ ↦ by simp, fun ⟨y, hy⟩ ↦ Subtype.ext (by
      have hy0 : y ≠ 0 := by simpa [H, U_forb, E] using hy
      dsimp only; omega)⟩
  rw [← e.tsum_eq (fun m ↦ mdpGreenKernel natLadderP H π ⟨a + 1, by simp [H, U_forb, E]⟩ m *
    stageCostKernel ρ H π m)]
  have hterm : ∀ b : ℕ, mdpGreenKernel natLadderP H π ⟨a + 1, by simp [H, U_forb, E]⟩ (e b) *
      stageCostKernel ρ H π (e b) = if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0 := fun b ↦ by
    have hπ1 : (π (b + 1) ()).toReal = 1 := by
      simpa [policyMatrix_apply] using sum_policyMatrix_row π (b + 1)
    have hR : stageCostKernel ρ H π (e b) = 1 := by
      rw [stageCostKernel_apply, tsum_fintype]; simp [e, hπ1, ρ]
    simp only [e, Equiv.coe_fn_mk] at hR ⊢; rw [hG b, hR, mul_one]
  rw [tsum_congr hterm]
  let g : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hshift : (fun b : ℕ ↦ if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0) =
      Function.extend (fun k : ℕ ↦ a + k) g 0 := by
    ext b; by_cases hab : a ≤ b
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hab)),
        (add_right_injective a).extend_apply g 0 k]; simp [g]
    · have hnotin : b ∉ Set.range (fun k : ℕ ↦ a + k) := by
        rintro ⟨k, rfl⟩; exact hab (Nat.le_add_right a k)
      rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hab h)),
        Function.extend_apply' _ _ _ hnotin]; rfl
  rw [hshift, tsum_extend_zero (add_right_injective a)]; exact tsum_geometric_two

/-- Infinite-carrier counterexamples showing `[Finite X]` and `[Finite U]` are indispensable in
Section VIII / IX.A (`\label{Thm.ConstraintOptimisation}`, `\label{Eq.SaddleBellman}`,
`\label{Subsection.LP}`): (1) on `X = Fin 3, U = ℕ` with `Subsingleton ↥H`, `hadamardDualOpt = 0`
strictly below `singleStateConstrainedValue = constrainedOptimalValue = 1` at `p = 1 / 2`, and
`singleStateConstrainedValue = 0` is unattained at `p = 1`; (2) on `X = ℕ, U = Unit`, bounded
costs and summable Green kernel give `singleStateConstrainedValue = 2`, while unbounded
`l_C(j) = 2 + C 2^{j-1}` (`C > 0`, `μ = 0`) solves both the countable LP inequality and the
`c = 0` countable Bellman equation strictly above `2`. -/
theorem discrepancy_duality_infinite_counterexample :
    (∃ (P_c : Fin 3 → ℕ → PMF (Fin 3)) (ρ ρ' : ℕ → Fin 3 → ℝ),
      let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}
      let H : Set (Fin 3) := (U_forb ∪ E)ᶜ; let h₀ : ↥H := ⟨0, by decide⟩
      Disjoint U_forb E ∧ Subsingleton ↥H ∧
      (∀ x ∈ U_forb, ∀ u : ℕ, P_c x u = PMF.pure x) ∧
      (∀ x ∈ E, ∀ u : ℕ, P_c x u = PMF.pure x) ∧
      (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∃ C : ℝ, ∀ u x, |ρ u x| ≤ C) ∧
      (∀ u x, 0 ≤ ρ' u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ' u x = 0) ∧
      (∃ C : ℝ, ∀ u x, |ρ' u x| ≤ C) ∧
      (∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H) ∧
      (singleStateSafePolicies P_c U_forb E (1 / 2) 0).Nonempty ∧
      (safePolicies P_c U_forb E (1 / 2)).Nonempty ∧
      singleStateConstrainedValue P_c ρ U_forb E (1 / 2) 0 = 1 ∧
      constrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 = 1 ∧
      hadamardDualOpt P_c ρ U_forb E (1 / 2) h₀ = 0 ∧
      (singleStateSafePolicies P_c U_forb E 1 0).Nonempty ∧
      singleStateConstrainedValue P_c ρ' U_forb E 1 0 = 0 ∧
      (∀ π ∈ singleStateSafePolicies P_c U_forb E 1 0,
        reachAvoidCost P_c ρ' U_forb E π 0 ≠ singleStateConstrainedValue P_c ρ' U_forb E 1 0)) ∧
    (∃ (P_c : ℕ → Unit → PMF ℕ) (ρ : Unit → ℕ → ℝ),
      let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H : Set ℕ := (U_forb ∪ E)ᶜ
      Disjoint U_forb E ∧ (∀ x ∈ E, ∀ u : Unit, P_c x u = PMF.pure x) ∧
      (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∃ C : ℝ, ∀ u x, |ρ u x| ≤ C) ∧
      (∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition P_c π) H ∧
        ∀ i : ↥H, Summable (mdpGreenKernel P_c H π i)) ∧
      (safePolicies P_c U_forb E 1).Nonempty ∧
      (∀ j : ↥H, singleStateConstrainedValue P_c ρ U_forb E 1 j.1 = 2) ∧
      ∀ C : ℝ, 0 ≤ C →
        let l : ↥H → ℝ := fun j ↦ 2 + C * (2 : ℝ) ^ (j.1 - 1)
        (∀ j : ↥H, 0 ≤ l j) ∧
        (∀ (π : Policy ℕ Unit) (m : ↥H),
          l m - ∑' j : ↥H, mdpTabooMatrix P_c H π m j * l j ≤
            stageCostKernel ρ H π m + (0 : ℝ) * forbiddenStepVec P_c U_forb H π m) ∧
        (∀ (d : ℕ → Unit) (m : ↥H),
          l m - ∑' j : ↥H, mdpTabooMatrix P_c H (purePolicy d) m j * l j ≤
            stageCostKernel ρ H (purePolicy d) m +
              (0 : ℝ) * forbiddenStepVec P_c U_forb H (purePolicy d) m) ∧
        (∀ j : ↥H, l j = ⨅ π : Policy ℕ Unit,
          (stageCostKernel ρ H π j + ∑' m : ↥H, mdpTabooMatrix P_c H π j m * l m)) ∧
        (0 < C → ∀ i : ↥H, singleStateConstrainedValue P_c ρ U_forb E 1 i.1 < l i - 1 * 0)) := by
  classical
  refine ⟨?_, ?_⟩
  · let ρ : ℕ → Fin 3 → ℝ := fun u x ↦ if u = 0 ∧ x = 0 then 1 else 0
    let ρ' : ℕ → Fin 3 → ℝ := fun u x ↦ if x = 0 then 1 / ((u : ℝ) + 1) else 0
    let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}
    let H : Set (Fin 3) := (U_forb ∪ E)ᶜ; let h₀ : ↥H := ⟨0, by decide⟩
    obtain ⟨hh₀_uniq, hTrans, hV_gen, hsafe⟩ := fin3Duality_eval
    have hρ_nn : ∀ u x, 0 ≤ ρ u x := fun u x ↦ by dsimp [ρ]; split_ifs <;> norm_num
    have hρ_UE : ∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0 := fun u x hx ↦ by
      rcases hx with hx | hx <;> simp_all [U_forb, E, ρ]
    have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C := ⟨1, fun u x ↦ by dsimp [ρ]; split_ifs <;> norm_num⟩
    have hρ'_nn : ∀ u x, 0 ≤ ρ' u x := fun u x ↦ by dsimp [ρ']; split_ifs <;> positivity
    have hρ'_UE : ∀ u, ∀ x ∈ U_forb ∪ E, ρ' u x = 0 := fun u x hx ↦ by
      rcases hx with hx | hx <;> simp_all [U_forb, E, ρ']
    have hρ'_bd : ∃ C : ℝ, ∀ u x, |ρ' u x| ≤ C := ⟨1, fun u x ↦ by
      dsimp [ρ']; split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
      · norm_num⟩
    have hV_rho : ∀ π : Policy (Fin 3) ℕ,
        reachAvoidCost fin3DualityP ρ U_forb E π 0 = (π 0 0).toReal := fun π ↦ by
      rw [hV_gen ρ hρ_bd hρ_UE π, tsum_eq_single 0 fun u hu ↦ by simp [ρ, hu]]; simp [ρ]
    let π₀ : Policy (Fin 3) ℕ := purePolicy (fun _ ↦ 0)
    have hπ₀_safe : safetyFun fin3DualityP U_forb E π₀ 0 = 1 / 2 := by
      rw [hsafe]; simp [π₀, purePolicy_apply, PMF.pure_apply]
    have hss_ne : (singleStateSafePolicies fin3DualityP U_forb E (1 / 2) 0).Nonempty :=
      ⟨π₀, (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 hπ₀_safe.le⟩
    have hsafe_ne : (safePolicies fin3DualityP U_forb E (1 / 2)).Nonempty :=
      ⟨π₀, (mem_safePolicies_iff _ _ _ _ _).2 fun x hx ↦ by
        have hx0 : x = 0 := congrArg Subtype.val (hh₀_uniq ⟨x, hx⟩)
        subst hx0; exact hπ₀_safe.le⟩
    have hss_val : singleStateConstrainedValue fin3DualityP ρ U_forb E (1 / 2) 0 = 1 := by
      have : Nonempty ↥(singleStateSafePolicies fin3DualityP U_forb E (1 / 2) 0) :=
        hss_ne.to_subtype
      have hsafe_one : ∀ π ∈ singleStateSafePolicies fin3DualityP U_forb E (1 / 2) 0,
          reachAvoidCost fin3DualityP ρ U_forb E π 0 = 1 := fun π hπ ↦ by
        have hsπ : Summable fun u : ℕ ↦ (π 0 u).toReal := by
          simpa [policyMatrix_apply] using summable_policyMatrix_row π 0
        have hs_eps : Summable fun n : ℕ ↦ (π 0 (n + 1)).toReal * (1 / (2 * ((n : ℝ) + 3))) :=
          (hsπ.comp_injective Nat.succ_injective).of_nonneg_of_le (fun _ ↦ by positivity)
            fun n ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
              (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        have hle := (mem_singleStateSafePolicies_iff _ _ _ _ _ _).1 hπ; rw [hsafe] at hle
        have h0 : ∀ n : ℕ, (π 0 (n + 1)).toReal = 0 := fun n ↦ by
          have htn := hs_eps.le_tsum n fun _ _ ↦ by positivity
          have hnn : 0 ≤ (π 0 (n + 1)).toReal := ENNReal.toReal_nonneg
          have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 3)) := by positivity
          nlinarith
        have hsum1 : ∑' u : ℕ, (π 0 u).toReal = 1 := by
          simpa [policyMatrix_apply] using sum_policyMatrix_row_tsum π 0
        rw [hsπ.tsum_eq_zero_add, tsum_congr h0, tsum_zero, add_zero] at hsum1
        rw [hV_rho, hsum1]
      rw [singleStateConstrainedValue_def,
        show (fun π : ↥(singleStateSafePolicies fin3DualityP U_forb E (1 / 2) 0) ↦
          reachAvoidCost fin3DualityP ρ U_forb E π.1 0) = fun _ ↦ (1 : ℝ) from
            funext fun π ↦ hsafe_one π.1 π.2]
      exact ciInf_const
    have hcon_val : constrainedOptimalValue fin3DualityP ρ U_forb E (1 / 2) 0 = 1 := by
      have : Subsingleton ↥H := ⟨fun a b ↦ (hh₀_uniq a).trans (hh₀_uniq b).symm⟩
      rw [← singleStateConstrainedValue_eq_constrainedOptimalValue_of_subsingleton _ _ _ _ _ h₀,
        hss_val]
    have hdual_val : hadamardDualOpt fin3DualityP ρ U_forb E (1 / 2) h₀ = 0 := by
      have hdual_c : ∀ c : ℝ, 0 ≤ c →
          hadamardDualFun fin3DualityP ρ U_forb E (1 / 2) (fun _ ↦ c) h₀ = 0 := fun c hc ↦ by
        have hge : 0 ≤ hadamardDualFun fin3DualityP ρ U_forb E (1 / 2) (fun _ ↦ c) h₀ := by
          have : Nonempty (Policy (Fin 3) ℕ) := ⟨π₀⟩
          rw [hadamardDualFun_def]; refine le_ciInf fun π ↦ ?_
          rw [hadamardLagrangian_apply, hV_rho, hsafe, add_sub_cancel_left]
          exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg hc (tsum_nonneg fun _ ↦ by positivity))
        have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 3)) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
        have hlim : Tendsto (fun n : ℕ ↦ c * (1 / (2 * ((n : ℝ) + 3)))) atTop (𝓝 0) := by
          simpa [mul_zero] using (tendsto_const_nhds (x := c)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
        have hle : hadamardDualFun fin3DualityP ρ U_forb E (1 / 2) (fun _ ↦ c) h₀ ≤ 0 := by
          refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
          let πn : Policy (Fin 3) ℕ := purePolicy (fun _ ↦ n + 1)
          have hL : hadamardLagrangian fin3DualityP ρ U_forb E (1 / 2) πn (fun _ ↦ c) h₀ =
              c * (1 / (2 * ((n : ℝ) + 3))) := by
            rw [hadamardLagrangian_apply, hV_rho, hsafe]
            have h0 : (πn 0 0).toReal = 0 := by simp [πn, purePolicy_apply, PMF.pure_apply]
            have hs : (∑' k : ℕ, (πn 0 (k + 1)).toReal * (1 / (2 * ((k : ℝ) + 3)))) =
                1 / (2 * ((n : ℝ) + 3)) := by
              rw [tsum_eq_single n fun k hk ↦ by simp [πn, purePolicy_apply, PMF.pure_apply, hk]]
              simp [πn, purePolicy_apply, PMF.pure_apply]
            rw [h0, zero_add, add_sub_cancel_left, hs]
          rw [← hL, hadamardDualFun_def]
          exact ciInf_le (bddBelow_hadamardLagrangian _ hρ_nn U_forb E (1 / 2) (fun _ ↦ hc) h₀).2 πn
        exact le_antisymm hle hge
      have : Nonempty {c : ℝ // 0 ≤ c} := ⟨⟨0, le_rfl⟩⟩
      rw [hadamardDualOpt_eq_iSup_const]
      simp_rw [show (fun c : {c : ℝ // 0 ≤ c} ↦
        hadamardDualFun fin3DualityP ρ U_forb E (1 / 2) (fun _ ↦ c.1) h₀) = fun _ ↦ (0 : ℝ) from
          funext fun c ↦ hdual_c c.1 c.2]
      exact ciSup_const
    have h1_ne : (singleStateSafePolicies fin3DualityP U_forb E 1 0).Nonempty :=
      ⟨π₀, (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 (safetyFun_le_one _ _ _ _ _)⟩
    have hV'_pos : ∀ π : Policy (Fin 3) ℕ,
        0 < reachAvoidCost fin3DualityP ρ' U_forb E π 0 := fun π ↦ by
      rw [hV_gen ρ' hρ'_bd hρ'_UE π]; simp only [ρ', ↓reduceIte]
      have hsum1 : ∑' u : ℕ, policyMatrix π 0 u = 1 := sum_policyMatrix_row_tsum π 0
      have hex : ∃ u₀ : ℕ, 0 < (π 0 u₀).toReal := by
        by_contra hno; push Not at hno
        have h0 : ∀ u : ℕ, policyMatrix π 0 u = 0 := fun u ↦
          le_antisymm (by simpa [policyMatrix_apply] using hno u) (policyMatrix_nonneg π 0 u)
        have hz : ∑' u : ℕ, policyMatrix π 0 u = 0 := by rw [tsum_congr h0, tsum_zero]
        linarith
      obtain ⟨u₀, hu₀⟩ := hex
      have hsumm : Summable fun u : ℕ ↦ (π 0 u).toReal * (1 / ((u : ℝ) + 1)) :=
        (summable_policyMatrix_row π 0).of_nonneg_of_le
          (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)) fun u ↦ by
            rw [policyMatrix_apply]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg
              (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity))
      exact lt_of_lt_of_le (mul_pos hu₀ (by positivity))
        (hsumm.le_tsum u₀ fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
    have h1_val : singleStateConstrainedValue fin3DualityP ρ' U_forb E 1 0 = 0 := by
      have : Nonempty ↥(singleStateSafePolicies fin3DualityP U_forb E 1 0) := h1_ne.to_subtype
      have hnn : ∀ π : ↥(singleStateSafePolicies fin3DualityP U_forb E 1 0),
          0 ≤ reachAvoidCost fin3DualityP ρ' U_forb E π.1 0 := fun π ↦ (hV'_pos π.1).le
      have hpure : ∀ n : ℕ, reachAvoidCost fin3DualityP ρ' U_forb E (purePolicy (fun _ ↦ n)) 0 =
          1 / ((n : ℝ) + 1) := fun n ↦ by
        rw [hV_gen ρ' hρ'_bd hρ'_UE]; simp only [ρ', ↓reduceIte]
        rw [tsum_eq_single n fun u hu ↦ by simp [purePolicy_apply, PMF.pure_apply, hu]]
        simp [purePolicy_apply, PMF.pure_apply]
      have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hge : (0 : ℝ) ≤ singleStateConstrainedValue fin3DualityP ρ' U_forb E 1 0 := by
        rw [singleStateConstrainedValue_def]; exact le_ciInf hnn
      have hle : singleStateConstrainedValue fin3DualityP ρ' U_forb E 1 0 ≤ 0 := by
        refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        have hbd' :
            BddBelow (Set.range fun π : ↥(singleStateSafePolicies fin3DualityP U_forb E 1 0) ↦
              reachAvoidCost fin3DualityP ρ' U_forb E π.1 0) :=
          ⟨(0 : ℝ), by rintro _ ⟨π, rfl⟩; exact hnn π⟩
        rw [← hpure n, singleStateConstrainedValue_def]
        exact ciInf_le hbd' ⟨purePolicy (fun _ ↦ n),
          (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 (safetyFun_le_one _ _ _ _ _)⟩
      exact le_antisymm hle hge
    refine ⟨fin3DualityP, ρ, ρ', Set.disjoint_singleton.2 (by decide),
      ⟨fun a b ↦ (hh₀_uniq a).trans (hh₀_uniq b).symm⟩,
      fun x hx u ↦ by rw [Set.mem_singleton_iff.1 hx]; rfl,
      fun x hx u ↦ by rw [Set.mem_singleton_iff.1 hx]; rfl,
      hρ_nn, hρ_UE, hρ_bd, hρ'_nn, hρ'_UE, hρ'_bd, hTrans, hss_ne, hsafe_ne, hss_val, hcon_val,
      hdual_val, h1_ne, h1_val, fun π _ heq ↦ by linarith [hV'_pos π]⟩
  · let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H : Set ℕ := (U_forb ∪ E)ᶜ
    let ρ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else 1
    obtain ⟨hTrans, hV_all⟩ := natLadder_eval
    have hsafe_ne : (safePolicies natLadderP U_forb E 1).Nonempty :=
      ⟨purePolicy fun _ ↦ (), (mem_safePolicies_iff _ _ _ _ _).2 fun _ _ ↦
        safetyFun_le_one _ _ _ _ _⟩
    have hss_val : ∀ j : ↥H, singleStateConstrainedValue natLadderP ρ U_forb E 1 j.1 = 2 :=
      fun j ↦ by
        have : Nonempty ↥(singleStateSafePolicies natLadderP U_forb E 1 j.1) :=
          ⟨⟨purePolicy fun _ ↦ (), (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2
            (safetyFun_le_one _ _ _ _ _)⟩⟩
        have heq : (fun π : ↥(singleStateSafePolicies natLadderP U_forb E 1 j.1) ↦
            reachAvoidCost natLadderP ρ U_forb E π.1 j.1) = fun _ ↦ (2 : ℝ) :=
          funext fun π ↦ hV_all π.1 j
        rw [singleStateConstrainedValue_def, heq]; exact ciInf_const
    refine ⟨natLadderP, ρ, Set.empty_disjoint E,
      fun x hx _ ↦ by rw [Set.mem_singleton_iff.1 hx]; simp [natLadderP],
      fun _ x ↦ by dsimp [ρ]; split_ifs <;> norm_num,
      fun _ x hx ↦ by
        have hx0 : x = 0 := by simpa [U_forb, E] using hx
        subst hx0; simp [ρ],
      ⟨1, fun _ x ↦ by dsimp [ρ]; split_ifs <;> norm_num⟩, hTrans, hsafe_ne, hss_val,
      fun C hC0 ↦ ?_⟩
    let l : ↥H → ℝ := fun j ↦ 2 + C * (2 : ℝ) ^ (j.1 - 1)
    have hBell : ∀ (π : Policy ℕ Unit) (j : ↥H),
        stageCostKernel ρ H π j + ∑' m : ↥H, mdpTabooMatrix natLadderP H π j m * l m = l j :=
      fun π j ↦ by
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa [H, U_forb, E] using j.2)
        have hj : j = ⟨a + 1, by simp [H, U_forb, E]⟩ := Subtype.ext ha; subst hj
        have hπ1 : (π (a + 1) ()).toReal = 1 := by
          simpa [policyMatrix_apply] using sum_policyMatrix_row π (a + 1)
        have hπ_enn : π (a + 1) () = 1 := by
          simpa [tsum_fintype] using (π (a + 1)).tsum_coe
        have hR : stageCostKernel ρ H π ⟨a + 1, by simp [H, U_forb, E]⟩ = 1 := by
          rw [stageCostKernel_apply, tsum_fintype]; simp [hπ1, ρ]
        have hPn : inducedTransition natLadderP π (a + 1) = natHalfLadderPMF a := by
          ext y; rw [inducedTransition_apply, PMF.bind_apply]
          simp [natLadderP, tsum_fintype, hπ_enn]
        have hsuc : natHalfLadderPMF a (a + 2) = ENNReal.ofReal (1 / 2) := by
          dsimp only [natHalfLadderPMF, DFunLike.coe]; simp
        have hQ : (∑' m : ↥H, mdpTabooMatrix natLadderP H π
              ⟨a + 1, by simp [H, U_forb, E]⟩ m * l m) =
            (1 / 2 : ℝ) * l ⟨a + 2, by simp [H, U_forb, E]⟩ := by
          rw [tsum_eq_single ⟨a + 2, by simp [H, U_forb, E]⟩ fun m hm ↦ ?_]
          · rw [mdpTabooMatrix_apply, hPn, hsuc, ENNReal.toReal_ofReal (by norm_num)]
          · have hm0 : m.1 ≠ 0 := by simpa [H, U_forb, E] using m.2
            have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
            have hz : natHalfLadderPMF a m.1 = 0 := by
              dsimp only [natHalfLadderPMF, DFunLike.coe]; simp [hma, hm0]
            rw [mdpTabooMatrix_apply, hPn, hz, ENNReal.toReal_zero, zero_mul]
        rw [hR, hQ]; dsimp only [l]
        simp only [Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega, pow_succ']; ring
    have : Nonempty (Policy ℕ Unit) := ⟨purePolicy fun _ ↦ ()⟩
    refine ⟨fun j ↦ by dsimp [l]; positivity, fun π m ↦ by linarith [hBell π m],
      fun d m ↦ by linarith [hBell (purePolicy d) m],
      fun j ↦ ((iInf_congr fun π ↦ hBell π j).trans ciInf_const).symm, fun hCpos i ↦ ?_⟩
    rw [hss_val i]; dsimp only [l]
    linarith [mul_pos hCpos (pow_pos (by norm_num : (0 : ℝ) < 2) (i.1 - 1))]

end Counterexample

end Papers.arxiv_2109_03307
