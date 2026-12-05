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

public import Papers.arxiv_2109_03307.ConstrainedProblem
public import Papers.arxiv_2109_03307.CountableBellman
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Locality and Relative Safety in Safe Dynamic Programming

This module formalizes Section X (`\label{Sec.LocalSafeDynamicProg}`) of Rafal Wisniewski and
Manuela L. Bujorianu, *Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard
Lean axioms: the finite and countable local neighbour expansions of `safetyFun`, `targetStepVec`
(`L_π`), `q`-relative safety (`IsRelativelySafe`), rectangular decomposition of `\overline{Π}_q`
into closed local action sets, `targetHitFun` (`T_π`) and countable `S_π + T_π = 1`, countable
repaired Lemma 5 together with its subsingleton converse and a 4-state counterexample to the
literal `"only if"` claim, relative-safe Bellman optimality and value iteration
(`relSafeBellman_spec`), and infinite-action / infinite-state counterexamples showing necessity of
finiteness in `relSafeBellman_spec`.

## Main declarations

* `Papers.«arxiv-2109.03307».safetyFun_local_expansion`,
  `Papers.«arxiv-2109.03307».safetyFun_local_expansion_countable`,
  `Papers.«arxiv-2109.03307».safetyBellmanOp_eq_iInf_pmf`,
  `Papers.«arxiv-2109.03307».targetStepVec`, `Papers.«arxiv-2109.03307».IsRelativelySafe`,
  `Papers.«arxiv-2109.03307».relativelySafePolicies`,
  `Papers.«arxiv-2109.03307».localRelSafeActions`,
  `Papers.«arxiv-2109.03307».relativelySafePolicies_eq_rectPolicySet`,
  `Papers.«arxiv-2109.03307».isClosed_image_localRelSafeActions`
* `Papers.«arxiv-2109.03307».targetHitFun`,
  `Papers.«arxiv-2109.03307».targetHitFun_restrict_eq_mdpGreenOp_mulVec`,
  `Papers.«arxiv-2109.03307».targetHitFun_eq_tsum_mdpGreenKernel`,
  `Papers.«arxiv-2109.03307».tsum_mdpTabooMatrix_add_stepVecs_eq_one`,
  `Papers.«arxiv-2109.03307».safetyFun_le_smul_targetHitFun_of_isRelativelySafe`,
  `Papers.«arxiv-2109.03307».mdpLaplacian_onesVec_eq_add_stepVecs`,
  `Papers.«arxiv-2109.03307».safetyFun_add_targetHitFun_le_one`,
  `Papers.«arxiv-2109.03307».safetyFun_add_targetHitFun_eq_one`,
  `Papers.«arxiv-2109.03307».mem_safePolicies_iff_le_div_targetHitFun`,
  `Papers.«arxiv-2109.03307».mem_safePolicies_of_isRelativelySafe_div`,
  `Papers.«arxiv-2109.03307».mem_safePolicies_of_isRelativelySafe_div_of_nonneg`,
  `Papers.«arxiv-2109.03307».lemma_safe_of_isRelativelySafe`,
  `Papers.«arxiv-2109.03307».mem_safePolicies_div_of_isRelativelySafe`,
  `Papers.«arxiv-2109.03307».isRelativelySafe_iff_mem_safePolicies_of_subsingleton`,
  `Papers.«arxiv-2109.03307».discrepancy_lemma5_only_if_counterexample`
* `Papers.«arxiv-2109.03307».relSafeOptimalValue`, `Papers.«arxiv-2109.03307».relSafeBellmanOp`,
  `Papers.«arxiv-2109.03307».relSafeBellmanOp_eq_iInf_pmf`,
  `Papers.«arxiv-2109.03307».relSafeBellman_spec`,
  `Papers.«arxiv-2109.03307».constrainedOptimalValue_le_relSafeOptimalValue`,
  `Papers.«arxiv-2109.03307».constrainedOptimalValue_le_relSafeOptimalValue_of_nonneg`,
  `Papers.«arxiv-2109.03307».discrepancy_relSafeBellman_infinite_counterexample`

## Source correspondence

* `\label{Sec.LocalSafeDynamicProg}` — `safetyFun_local_expansion`,
  `safetyFun_local_expansion_countable`, `relSafeOptimalValue`, `relSafeBellmanOp`,
  `relSafeBellmanOp_eq_iInf_pmf`, `relSafeBellman_spec`,
  `discrepancy_relSafeBellman_infinite_counterexample`.
* `\label{Def.RelativeSafety}`, `\label{Eq.relativeSafety}` — `targetStepVec`, `IsRelativelySafe`,
  `relativelySafePolicies`, `localRelSafeActions`, `targetHitFun`,
  `safetyFun_le_smul_targetHitFun_of_isRelativelySafe`.
* Section X, Lemma 5 — `mdpLaplacian_onesVec_eq_add_stepVecs`,
  `tsum_mdpTabooMatrix_add_stepVecs_eq_one`, `safetyFun_add_targetHitFun_eq_one`,
  `mem_safePolicies_iff_le_div_targetHitFun`, `lemma_safe_of_isRelativelySafe`,
  `isRelativelySafe_iff_mem_safePolicies_of_subsingleton`.

## Formalization notes

* In Section X of `arXiv:2109.03307v1`, Lemma 5 states that a Markov chain is `p`-safe *only if*
  it is `q`-relatively safe with `q = p / (1 - p)`, whereas the proof (lines 980–1000) establishes
  the converse `"if"` implication (`lemma_safe_of_isRelativelySafe`). When `|H| ≥ 2`, the literal
  `"only if"` claim fails (`discrepancy_lemma5_only_if_counterexample`); when `H` is subsingleton,
  both directions hold (`isRelativelySafe_iff_mem_safePolicies_of_subsingleton`).
* The relative-safe Bellman uniqueness, attainment, and LP characterization stated in Section X
  rely on finite state and action spaces (`discrepancy_relSafeBellman_infinite_counterexample`).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

private theorem sum_subtype_eq_sum_of_eq_zero {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (g : α → ℝ) (hg : ∀ x ∉ S, g x = 0) : ∑ s : S, g s.1 = ∑ x : α, g x := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (· ∈ S) Finset.univ)
    (fun x _ hx ↦ hg x (by simpa using hx))]
  exact Finset.sum_bij (fun (s : S) _ ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Section X.1: Local Expansion of Safety Evaluation -/

/-- Local neighbour expansion for `safetyFun` at `i ∈ (U_forb ∪ E)ᶜ` (Section X, line 938). -/
theorem safetyFun_local_expansion {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    [Fintype ↥(U_forb ∪ E)ᶜ] [Fintype U_forb]
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 =
      ∑ u : U, ((∑ k : U_forb, (P_c i.1 u k.1).toReal +
        ∑ j : ↥(U_forb ∪ E)ᶜ, (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
          policyMatrix π i.1 u) := by
  classical
  have hfp := congrFun (lemma_matrixSafety_of_isTabooTransientOn P_c hUE π hT).2.1 i
  rw [hfp, Pi.add_apply, Matrix.mulVec, dotProduct, forbiddenStepVec_eq_sum]
  have htab : (∑ j : ↥(U_forb ∪ E)ᶜ,
        mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j * safetyFun P_c U_forb E π j.1) =
      ∑ u : U, policyMatrix π i.1 u *
        ∑ j : ↥(U_forb ∪ E)ᶜ, (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1 := by
    simp_rw [mdpTabooMatrix_apply_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [htab, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Countable-space local neighbour expansion for `safetyFun` at `i ∈ (U_forb ∪ E)ᶜ`. -/
theorem safetyFun_local_expansion_countable {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    (π : Policy X U) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 =
      ∑' u : U, ((∑' k : U_forb, (P_c i.1 u k.1).toReal) +
        ∑' j : ↥(U_forb ∪ E)ᶜ,
          (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
          policyMatrix π i.1 u := by
  let H := (U_forb ∪ E)ᶜ
  rw [safetyFun_restrict_eq_add_tsum_countable P_c hUE π i, add_comm, forbiddenStepVec_apply]
  have hsub_le_one : ∀ (S : Set X) (u : U),
      (∑' s : S, (P_c i.1 u s.1).toReal) ≤ 1 := fun S u ↦
    ((summable_controlTransition_row P_c i.1 u).comp_injective
      Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
      (summable_controlTransition_row P_c i.1 u) |>.trans_eq
      (sum_controlTransition_row_tsum P_c i.1 u)
  have htab_term : ∀ j : H,
      mdpTabooMatrix P_c H π i j * safetyFun P_c U_forb E π j.1 =
        ∑' u : U, ((P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
          policyMatrix π i.1 u := fun j ↦ by
    have hs : Summable fun u : U ↦ policyMatrix π i.1 u * (P_c i.1 u j.1).toReal := by
      simpa only [policyMatrix_apply] using summable_inducedTransition_mul P_c π i.1 j.1
    rw [mdpTabooMatrix_apply_tsum, ← hs.tsum_mul_right]
    exact tsum_congr fun u ↦ by ring
  have hrow_sub : ∀ u : U, Summable fun j : H ↦
      (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1 := fun u ↦
    ((summable_controlTransition_row P_c i.1 u).comp_injective
      Subtype.coe_injective).of_nonneg_of_le
      (fun j ↦ mul_nonneg ENNReal.toReal_nonneg (safetyFun_nonneg P_c U_forb E π j.1))
      (fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (safetyFun_le_one P_c U_forb E π j.1))
  have hrow_u : ∀ u : U, Summable fun j : H ↦
      ((P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) * policyMatrix π i.1 u :=
    fun u ↦ (hrow_sub u).mul_right _
  have hcol_j : ∀ j : H, Summable fun u : U ↦
      ((P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) * policyMatrix π i.1 u :=
    fun j ↦ by
      have hs : Summable fun u : U ↦ policyMatrix π i.1 u * (P_c i.1 u j.1).toReal := by
        simpa only [policyMatrix_apply] using summable_inducedTransition_mul P_c π i.1 j.1
      exact (hs.mul_right (safetyFun P_c U_forb E π j.1)).congr fun u ↦ by ring
  have hsum_S_prod : Summable fun u : U ↦
      ∑' j : H, ((P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
        policyMatrix π i.1 u :=
    (summable_policyMatrix_row π i.1).of_nonneg_of_le
      (fun u ↦ tsum_nonneg fun _ ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (safetyFun_nonneg P_c U_forb E π _))
          (policyMatrix_nonneg π i.1 u))
      fun u ↦ by
        rw [tsum_mul_right]
        have h1 : (∑' j : H, (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) ≤
            ∑' j : H, (P_c i.1 u j.1).toReal :=
          (hrow_sub u).tsum_le_tsum
            (fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
              (safetyFun_le_one P_c U_forb E π j.1))
            ((summable_controlTransition_row P_c i.1 u).comp_injective Subtype.coe_injective)
        exact mul_le_of_le_one_left (policyMatrix_nonneg π i.1 u) (h1.trans (hsub_le_one H u))
  have hprod : Summable fun p : U × H ↦
      ((P_c i.1 p.1 p.2.1).toReal * safetyFun P_c U_forb E π p.2.1) *
        policyMatrix π i.1 p.1 :=
    (summable_prod_of_nonneg (f := fun p : U × H ↦
      ((P_c i.1 p.1 p.2.1).toReal * safetyFun P_c U_forb E π p.2.1) *
        policyMatrix π i.1 p.1) fun p ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (safetyFun_nonneg P_c U_forb E π p.2.1))
        (policyMatrix_nonneg π i.1 p.1)).2 ⟨hrow_u, hsum_S_prod⟩
  have hsum_S : Summable fun u : U ↦
      (∑' j : H, (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
        policyMatrix π i.1 u := hsum_S_prod.congr fun u ↦ by rw [tsum_mul_right]
  have hsum_K : Summable fun u : U ↦
      policyMatrix π i.1 u * ∑' k : U_forb, (P_c i.1 u k.1).toReal :=
    (summable_policyMatrix_row π i.1).of_nonneg_of_le
      (fun u ↦ mul_nonneg (policyMatrix_nonneg π i.1 u)
        (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg))
      fun u ↦ mul_le_of_le_one_right (policyMatrix_nonneg π i.1 u) (hsub_le_one U_forb u)
  have hS_eq : (∑' j : H, mdpTabooMatrix P_c H π i j * safetyFun P_c U_forb E π j.1) =
      ∑' u : U, (∑' j : H, (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
        policyMatrix π i.1 u := by
    calc (∑' j : H, mdpTabooMatrix P_c H π i j * safetyFun P_c U_forb E π j.1)
        = ∑' (j : H) (u : U), ((P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
            policyMatrix π i.1 u := tsum_congr htab_term
      _ = ∑' q : H × U, ((P_c i.1 q.2 q.1.1).toReal * safetyFun P_c U_forb E π q.1.1) *
            policyMatrix π i.1 q.2 := (hprod.prod_symm.tsum_prod' hcol_j).symm
      _ = ∑' p : U × H, ((P_c i.1 p.1 p.2.1).toReal * safetyFun P_c U_forb E π p.2.1) *
            policyMatrix π i.1 p.1 := (Equiv.prodComm H U).tsum_eq fun p : U × H ↦
              ((P_c i.1 p.1 p.2.1).toReal * safetyFun P_c U_forb E π p.2.1) *
                policyMatrix π i.1 p.1
      _ = ∑' (u : U) (j : H), ((P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
            policyMatrix π i.1 u := hprod.tsum_prod' hrow_u
      _ = ∑' u : U, (∑' j : H, (P_c i.1 u j.1).toReal * safetyFun P_c U_forb E π j.1) *
            policyMatrix π i.1 u := tsum_congr fun u ↦ by rw [tsum_mul_right]
  rw [hS_eq, ← hsum_K.tsum_add hsum_S]
  exact tsum_congr fun u ↦ by ring

/-- Local action-distribution formula for `safetyBellmanOp` at state `i ∈ H`. -/
theorem safetyBellmanOp_eq_iInf_pmf {X U : Type*} [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) (U_forb H : Set X) [Fintype U_forb] [Fintype H] (S : H → ℝ) (i : H) :
    safetyBellmanOp P_c U_forb H S i =
      ⨅ p : PMF U, ∑ u : U, (p u).toReal *
        ((∑ k : U_forb, (P_c i.1 u k.1).toReal) + ∑ j : H, (P_c i.1 u j.1).toReal * S j) := by
  let r : U → H → ℝ := fun u j ↦ ∑ k : U_forb, (P_c j.1 u k.1).toReal
  have hrect : safetyBellmanOp P_c U_forb H S i =
      rectBellmanOp P_c r (fun _ : H ↦ Set.univ) S i := by
    rw [safetyBellmanOp_def, rectBellmanOp_def]
    let e : Policy X U ≃ ↥(rectPolicySet (X := X) (U := U) (H := H) (fun _ ↦ Set.univ)) :=
      ⟨fun π ↦ ⟨π, (mem_rectPolicySet_iff _ π).2 fun _ ↦ Set.mem_univ _⟩,
        Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact e.iInf_congr fun π ↦ by
      dsimp [e, r]; simp_rw [forbiddenStepVec_eq_sum]; simp [policyMatrix_apply]
  rw [hrect, rectBellmanOp_eq_iInf_pmf P_c r (fun _ ↦ Set.univ_nonempty) S i]
  exact (Equiv.Set.univ (PMF U)).iInf_congr fun _ ↦ rfl

/-! ### Section X.2: Target Exit Vector and Definition 1 (`q`-Relative Safety) -/

section RelativeSafetyDefs
variable {X U : Type*}

/-- One-step target-set exit vector `L_π(i) = ∑' u, π_{iu} ∑' e ∈ E, P_c(i, u, e)` on `H`
(`\label{Def.RelativeSafety}`). -/
def targetStepVec (P_c : X → U → PMF X) (E H : Set X) (π : Policy X U) (i : H) : ℝ :=
  ∑' u : U, policyMatrix π i.1 u * ∑' e : E, (P_c i.1 u e.1).toReal
/-- Unfolding identity for `targetStepVec`. -/
theorem targetStepVec_def (P_c : X → U → PMF X) (E H : Set X) (π : Policy X U) :
    targetStepVec P_c E H π =
      fun i ↦ ∑' u : U, policyMatrix π i.1 u * ∑' e : E, (P_c i.1 u e.1).toReal := by rfl
/-- Coordinate evaluation of `targetStepVec`. -/
@[simp, grind =] theorem targetStepVec_apply (P_c : X → U → PMF X) (E H : Set X)
    (π : Policy X U) (i : H) :
    targetStepVec P_c E H π i =
      ∑' u : U, policyMatrix π i.1 u * ∑' e : E, (P_c i.1 u e.1).toReal := by rfl

/-- Finite-sum unfolding identity for `targetStepVec`. -/
theorem targetStepVec_def_sum [Fintype U] (P_c : X → U → PMF X) (E H : Set X) [Fintype E]
    (π : Policy X U) :
    targetStepVec P_c E H π =
      fun i ↦ ∑ u : U, policyMatrix π i.1 u * ∑ e : E, (P_c i.1 u e.1).toReal := by
  ext i; simp_rw [targetStepVec_apply, tsum_fintype]

/-- Finite-sum coordinate evaluation of `targetStepVec`. -/
theorem targetStepVec_eq_sum [Fintype U] (P_c : X → U → PMF X) (E H : Set X) [Fintype E]
    (π : Policy X U) (i : H) :
    targetStepVec P_c E H π i =
      ∑ u : U, policyMatrix π i.1 u * ∑ e : E, (P_c i.1 u e.1).toReal := by
  simp_rw [targetStepVec_apply, tsum_fintype]

/-- Duality of `targetStepVec` and `forbiddenStepVec` upon replacing `U_forb` by `E`. -/
theorem targetStepVec_eq_forbiddenStepVec (P_c : X → U → PMF X) (E H : Set X)
    (π : Policy X U) : targetStepVec P_c E H π = forbiddenStepVec P_c E H π := by
  ext i; rw [targetStepVec_apply, forbiddenStepVec_apply]
/-- Nonnegativity of `targetStepVec`. -/
theorem targetStepVec_nonneg (P_c : X → U → PMF X) (E H : Set X) (π : Policy X U)
    (i : H) : 0 ≤ targetStepVec P_c E H π i := by
  rw [targetStepVec_eq_forbiddenStepVec]; exact forbiddenStepVec_nonneg P_c E H π i
/-- Upper bound `targetStepVec P_c E H π i ≤ 1`. -/
theorem targetStepVec_le_one (P_c : X → U → PMF X) (E H : Set X)
    (π : Policy X U) (i : H) : targetStepVec P_c E H π i ≤ 1 := by
  rw [targetStepVec_eq_forbiddenStepVec]; exact forbiddenStepVec_le_one P_c E H π i
/-- Infinite-sum over induced transitions to `E` for `targetStepVec`. -/
theorem targetStepVec_eq_tsum_inducedTransition (P_c : X → U → PMF X) (E H : Set X)
    (π : Policy X U) (i : H) :
    targetStepVec P_c E H π i = ∑' e : E, (inducedTransition P_c π i.1 e.1).toReal := by
  rw [targetStepVec_eq_forbiddenStepVec]
  exact forbiddenStepVec_eq_tsum_inducedTransition P_c E H π i
/-- Sum over induced transitions to `E` for `targetStepVec`. -/
theorem targetStepVec_eq_sum_inducedTransition (P_c : X → U → PMF X) (E H : Set X) [Fintype E]
    (π : Policy X U) (i : H) :
    targetStepVec P_c E H π i = ∑ e : E, (inducedTransition P_c π i.1 e.1).toReal := by
  rw [targetStepVec_eq_forbiddenStepVec]
  exact forbiddenStepVec_eq_sum_inducedTransition P_c E H π i
/-- Submatrix-ones representation `L_π = P_H^E(π) 1_E` (`\label{Def.RelativeSafety}`). -/
theorem targetStepVec_eq_submatrix_mulVec (P_c : X → U → PMF X) (E H : Set X) [Fintype E]
    (π : Policy X U) : targetStepVec P_c E H π =
      (Matrix.of fun (i : H) (e : E) ↦ mdpTransitionMatrix P_c π i.1 e.1) *ᵥ onesVec E := by
  rw [targetStepVec_eq_forbiddenStepVec]; exact forbiddenStepVec_eq_submatrix_mulVec P_c E H π

/-- **Definition 1** (`\label{Def.RelativeSafety}`, `\label{Eq.relativeSafety}`):
policy `π` is `q`-relatively safe iff `K_π ≤ q • L_π` on `H = (U_forb ∪ E)ᶜ`. -/
def IsRelativelySafe (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (π : Policy X U) : Prop :=
  forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π ≤ q • targetStepVec P_c E (U_forb ∪ E)ᶜ π
/-- Unfolding identity for `IsRelativelySafe`. -/
theorem isRelativelySafe_def (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (π : Policy X U) :
    IsRelativelySafe P_c U_forb E q π =
      (forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π ≤
        q • targetStepVec P_c E (U_forb ∪ E)ᶜ π) := by rfl
/-- Vector inequality characterization of `IsRelativelySafe`. -/
@[simp, grind =] theorem isRelativelySafe_iff (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (π : Policy X U) :
    IsRelativelySafe P_c U_forb E q π ↔
      forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π ≤
        q • targetStepVec P_c E (U_forb ∪ E)ᶜ π := by rfl

/-- Statewise inequality characterization of `IsRelativelySafe`. -/
theorem isRelativelySafe_iff_forall (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (π : Policy X U) :
    IsRelativelySafe P_c U_forb E q π ↔
      ∀ i : ↥(U_forb ∪ E)ᶜ, forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i ≤
        q * targetStepVec P_c E (U_forb ∪ E)ᶜ π i := by
  rw [isRelativelySafe_iff]
  exact ⟨fun h i ↦ by simpa using h i, fun h i ↦ by simpa using h i⟩

/-- Monotonicity of `IsRelativelySafe` in the relative-safety threshold `q`. -/
theorem IsRelativelySafe.mono {P_c : X → U → PMF X} {U_forb E : Set X}
    {q₁ q₂ : ℝ} {π : Policy X U}
    (h : IsRelativelySafe P_c U_forb E q₁ π) (hq : q₁ ≤ q₂) :
    IsRelativelySafe P_c U_forb E q₂ π := by
  rw [isRelativelySafe_iff_forall] at h ⊢
  exact fun i ↦ (h i).trans (mul_le_mul_of_nonneg_right hq (targetStepVec_nonneg P_c E _ π i))

/-- Admissible set `\overline{Π}_q` of `q`-relatively safe policies (Section X, line 1011). -/
def relativelySafePolicies (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) : Set (Policy X U) :=
  {π | IsRelativelySafe P_c U_forb E q π}
/-- Unfolding identity for `relativelySafePolicies`. -/
theorem relativelySafePolicies_def (P_c : X → U → PMF X) (U_forb E : Set X) (q : ℝ) :
    relativelySafePolicies P_c U_forb E q = {π | IsRelativelySafe P_c U_forb E q π} := by rfl
/-- Membership characterization for `relativelySafePolicies`. -/
@[simp, grind =] theorem mem_relativelySafePolicies_iff (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (π : Policy X U) :
    π ∈ relativelySafePolicies P_c U_forb E q ↔ IsRelativelySafe P_c U_forb E q π := by rfl

/-- Local action-distribution set at `i ∈ (U_forb ∪ E)ᶜ` enforcing `K_π(i) ≤ q L_π(i)`. -/
def localRelSafeActions (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (i : ↥(U_forb ∪ E)ᶜ) : Set (PMF U) :=
  {p | (∑' u : U, (p u).toReal * ∑' k : U_forb, (P_c i.1 u k.1).toReal) ≤
    q * (∑' u : U, (p u).toReal * ∑' e : E, (P_c i.1 u e.1).toReal)}
/-- Unfolding identity for `localRelSafeActions`. -/
theorem localRelSafeActions_def (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    localRelSafeActions P_c U_forb E q i =
      {p | (∑' u : U, (p u).toReal * ∑' k : U_forb, (P_c i.1 u k.1).toReal) ≤
        q * (∑' u : U, (p u).toReal * ∑' e : E, (P_c i.1 u e.1).toReal)} := by rfl
/-- Membership characterization for `localRelSafeActions`. -/
@[simp, grind =] theorem mem_localRelSafeActions_iff (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (i : ↥(U_forb ∪ E)ᶜ) (p : PMF U) :
    p ∈ localRelSafeActions P_c U_forb E q i ↔
      (∑' u : U, (p u).toReal * ∑' k : U_forb, (P_c i.1 u k.1).toReal) ≤
        q * (∑' u : U, (p u).toReal * ∑' e : E, (P_c i.1 u e.1).toReal) := by rfl

/-- Finite-sum membership characterization for `localRelSafeActions`. -/
theorem mem_localRelSafeActions_iff_sum [Fintype U] (P_c : X → U → PMF X) (U_forb E : Set X)
    [Fintype U_forb] [Fintype E] (q : ℝ) (i : ↥(U_forb ∪ E)ᶜ) (p : PMF U) :
    p ∈ localRelSafeActions P_c U_forb E q i ↔
      (∑ u : U, (p u).toReal * ∑ k : U_forb, (P_c i.1 u k.1).toReal) ≤
        q * (∑ u : U, (p u).toReal * ∑ e : E, (P_c i.1 u e.1).toReal) := by
  simp only [mem_localRelSafeActions_iff, tsum_fintype]

/-- Locality of `q`-relative safety:
`\overline{Π}_q = rectPolicySet (localRelSafeActions ...)`. -/
theorem relativelySafePolicies_eq_rectPolicySet (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) :
    relativelySafePolicies P_c U_forb E q =
      rectPolicySet (localRelSafeActions P_c U_forb E q) := by
  ext π
  rw [mem_relativelySafePolicies_iff, isRelativelySafe_iff_forall, mem_rectPolicySet_iff]
  exact forall_congr' fun i ↦ by
    rw [mem_localRelSafeActions_iff, forbiddenStepVec_apply, targetStepVec_apply]
    simp_rw [policyMatrix_apply]

/-- The image of `localRelSafeActions P_c U_forb E q i` in `ℝ^U` is closed. -/
theorem isClosed_image_localRelSafeActions [Finite U] (P_c : X → U → PMF X) (U_forb E : Set X)
    (q : ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) ''
      localRelSafeActions P_c U_forb E q i) := by
  classical
  cases nonempty_fintype U
  let emb : PMF U → (U → ℝ) := fun p u ↦ (p u).toReal
  have heq : emb '' localRelSafeActions P_c U_forb E q i = (emb '' Set.univ) ∩
      {α : U → ℝ | (∑ u : U, α u * ∑' k : U_forb, (P_c i.1 u k.1).toReal) ≤
        q * (∑ u : U, α u * ∑' e : E, (P_c i.1 u e.1).toReal)} := by
    ext α; constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, Set.mem_univ p, rfl⟩, ?_⟩
      simp only [emb, Set.mem_ofPred_eq]
      simpa only [tsum_fintype] using (mem_localRelSafeActions_iff _ _ _ _ _ _).1 hp
    · rintro ⟨⟨p, _, rfl⟩, hle⟩
      refine ⟨p, (mem_localRelSafeActions_iff _ _ _ _ _ _).2 ?_, rfl⟩
      simp only [emb, Set.mem_ofPred_eq] at hle
      simpa only [tsum_fintype] using hle
  rw [heq]
  exact (isClosed_image_pmf_univ U).inter (isClosed_le (by fun_prop) (by fun_prop))

end RelativeSafetyDefs

/-! ### Section X.3: Target Hitting Function, Partition Identities, and Repaired Lemma 5 -/

section TargetHitDefs
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Reach-avoid target hitting probability `T_π(i) = ℙ_π^i[τ_E < τ_{U_forb}]` (Section X). -/
def targetHitFun (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) : ℝ :=
  safetyFun P_c E U_forb π i
/-- Unfolding identity for `targetHitFun`. -/
theorem targetHitFun_def (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) :
    targetHitFun P_c U_forb E π i = safetyFun P_c E U_forb π i := by rfl
/-- Nonnegativity of `targetHitFun`. -/
theorem targetHitFun_nonneg (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) :
    0 ≤ targetHitFun P_c U_forb E π i := by
  rw [targetHitFun_def]; exact safetyFun_nonneg P_c E U_forb π i
/-- Upper bound `targetHitFun P_c U_forb E π i ≤ 1`. -/
theorem targetHitFun_le_one (P_c : X → U → PMF X) (U_forb E : Set X) (π : Policy X U) (i : X) :
    targetHitFun P_c U_forb E π i ≤ 1 := by
  rw [targetHitFun_def]; exact safetyFun_le_one P_c E U_forb π i
end TargetHitDefs

private theorem mdpGreenOp_mulVec_congr_set {X U : Type*} [DecidableEq X]
    {H₁ H₂ : Set X} (h : H₁ = H₂) [inst₁ : Fintype H₁] [inst₂ : Fintype H₂]
    (P_c : X → U → PMF X) (π : Policy X U) (v₁ : H₁ → ℝ) (v₂ : H₂ → ℝ)
    (hv : ∀ (i₁ : H₁) (i₂ : H₂), i₁.1 = i₂.1 → v₁ i₁ = v₂ i₂)
    (i₁ : H₁) (i₂ : H₂) (hi : i₁.1 = i₂.1) :
    (mdpGreenOp P_c H₁ π *ᵥ v₁) i₁ = (mdpGreenOp P_c H₂ π *ᵥ v₂) i₂ := by
  subst h
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  obtain rfl : v₁ = v₂ := funext fun j ↦ hv j j rfl
  obtain rfl : i₁ = i₂ := Subtype.ext hi
  rfl

/-- Green-operator representation `T_π|_H = G(π) L_π` on `H = (U_forb ∪ E)ᶜ` (Section X). -/
theorem targetHitFun_restrict_eq_mdpGreenOp_mulVec {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E) (π : Policy X U)
    [Fintype ↥(U_forb ∪ E)ᶜ]
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    (fun i : ↥(U_forb ∪ E)ᶜ ↦ targetHitFun P_c U_forb E π i.1) =
      mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ targetStepVec P_c E (U_forb ∪ E)ᶜ π := by
  classical
  cases nonempty_fintype X
  have hcomm : (E ∪ U_forb)ᶜ = (U_forb ∪ E)ᶜ := congrArg compl (Set.union_comm E U_forb)
  have hTE : IsTabooTransientOn (inducedTransition P_c π) (E ∪ U_forb)ᶜ := hcomm.symm ▸ hT
  have hmat := (lemma_matrixSafety_of_isTabooTransientOn P_c hUE.symm π hTE).1
  ext i
  have hiE : i.1 ∈ (E ∪ U_forb)ᶜ := by rw [hcomm]; exact i.2
  rw [targetHitFun_def]
  exact (congrFun hmat ⟨i.1, hiE⟩).trans
    (mdpGreenOp_mulVec_congr_set hcomm P_c π _ _
      (fun j₁ j₂ hj ↦ by simp [forbiddenStepVec_apply, targetStepVec_apply, hj]) ⟨i.1, hiE⟩ i rfl)

/-- Countable Green-kernel representation of `targetHitFun` on `H = (U_forb ∪ E)ᶜ`. -/
theorem targetHitFun_eq_tsum_mdpGreenKernel {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    (π : Policy X U) (i : ↥(U_forb ∪ E)ᶜ) :
    targetHitFun P_c U_forb E π i.1 =
      ∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        targetStepVec P_c E (U_forb ∪ E)ᶜ π m := by
  let e : ↥(E ∪ U_forb)ᶜ ≃ ↥(U_forb ∪ E)ᶜ :=
    ⟨fun j ↦ ⟨j.1, by simpa only [Set.union_comm] using j.2⟩,
     fun j ↦ ⟨j.1, by simpa only [Set.union_comm] using j.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [targetHitFun_def, show safetyFun P_c E U_forb π i.1 =
      safetyFun P_c E U_forb π (e.symm i).1 from rfl,
    safetyFun_eq_tsum_mdpGreenKernel P_c hUE.symm π (e.symm i), ← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  congr 1
  · simp only [mdpGreenKernel_def, greenKernel_def, tabooKernelPow_def]
    congr 4; ext ω; simp only [Set.mem_compl_iff, Set.mem_union, or_comm]; rfl
  · rw [targetStepVec_apply, forbiddenStepVec_apply]; rfl

/-- Countable row-sum partition on `H = (U_forb ∪ E)ᶜ`:
`∑' j, Q(π)(i, j) + K_π(i) + L_π(i) = 1`. -/
theorem tsum_mdpTabooMatrix_add_stepVecs_eq_one {X U : Type*}
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    (π : Policy X U) (i : ↥(U_forb ∪ E)ᶜ) :
    (∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j) +
      forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π i +
      targetStepVec P_c E (U_forb ∪ E)ᶜ π i = 1 := by
  classical
  let H := (U_forb ∪ E)ᶜ
  let f : X → ℝ := fun x ↦ mdpTransitionMatrix P_c π i.1 x
  have hf_nn : ∀ x : X, 0 ≤ f x := fun x ↦ mdpTransitionMatrix_nonneg P_c π i.1 x
  have hf_sum : Summable f := summable_mdpTransitionMatrix_row P_c π i.1
  have hind_sum : ∀ S : Set X, Summable (S.indicator f) := fun S ↦
    hf_sum.of_nonneg_of_le (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) x)
      (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hf_nn x])
  have hpart : ∀ x : X, H.indicator f x + U_forb.indicator f x + E.indicator f x = f x :=
    fun x ↦ by
      by_cases hxH : x ∈ H
      · have hxU : x ∉ U_forb := fun h ↦ hxH (Set.mem_union_left E h)
        have hxE : x ∉ E := fun h ↦ hxH (Set.mem_union_right U_forb h)
        simp [hxH, hxU, hxE]
      · simp only [H, Set.mem_compl_iff, not_not, Set.mem_union] at hxH
        rcases hxH with hxU | hxE
        · simp [H, hxU, hUE.notMem_of_mem_left hxU]
        · simp [H, hxE, hUE.notMem_of_mem_right hxE]
  rw [forbiddenStepVec_eq_tsum_inducedTransition, targetStepVec_eq_tsum_inducedTransition]
  simp_rw [mdpTabooMatrix_apply, ← mdpTransitionMatrix_apply_toReal]
  change (∑' j : H, f j.1) + (∑' k : U_forb, f k.1) + (∑' e : E, f e.1) = 1
  rw [_root_.tsum_subtype H f, _root_.tsum_subtype U_forb f, _root_.tsum_subtype E f,
    ← (hind_sum H).tsum_add (hind_sum U_forb),
    ← ((hind_sum H).add (hind_sum U_forb)).tsum_add (hind_sum E), tsum_congr hpart]
  exact sum_mdpTransitionMatrix_row_tsum P_c π i.1

/-- Row-sum partition `1_H = Q(π) 1_H + K_π + L_π` on `H = (U_forb ∪ E)ᶜ`
(Section X, line 982). -/
theorem onesVec_eq_mdpTabooMatrix_mulVec_add_stepVecs {X U : Type*}
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    [Fintype ↥(U_forb ∪ E)ᶜ] (π : Policy X U) :
    onesVec ↥(U_forb ∪ E)ᶜ =
      mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ +
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π + targetStepVec P_c E (U_forb ∪ E)ᶜ π := by
  ext i
  rw [onesVec_apply, Pi.add_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  simp_rw [onesVec_apply, mul_one]
  rw [← show (∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j) =
      ∑ j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π i j from tsum_fintype _]
  exact (tsum_mdpTabooMatrix_add_stepVecs_eq_one P_c hUE π i).symm

/-- Laplacian exit identity `Δ(π) 1_H = K_π + L_π` on `H = (U_forb ∪ E)ᶜ`
(Section X, line 986). -/
theorem mdpLaplacian_onesVec_eq_add_stepVecs {X U : Type*} [DecidableEq X]
    (P_c : X → U → PMF X) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    [Fintype ↥(U_forb ∪ E)ᶜ] (π : Policy X U) :
    mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ =
      forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π + targetStepVec P_c E (U_forb ∪ E)ᶜ π := by
  rw [mdpLaplacian_mulVec]; ext i
  have h := congrFun (onesVec_eq_mdpTabooMatrix_mulVec_add_stepVecs P_c hUE π) i
  simp only [Pi.sub_apply, Pi.add_apply] at h ⊢; linarith

section PartitionIdentities
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

private theorem measurableSet_firstHitTime_lt {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (U_forb E : Set α) :
    MeasurableSet {w : ℕ → α | firstHitTime U_forb w < firstHitTime E w} := by
  have heq : {w : ℕ → α | firstHitTime U_forb w < firstHitTime E w} =
      ⋃ t : ℕ, {w | firstHitTime U_forb w = (t : WithTop ℕ)} ∩
        {w | (t : WithTop ℕ) < firstHitTime E w} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨t, h1, h2⟩ ↦ h1 ▸ h2⟩
    lift firstHitTime U_forb w to ℕ using ne_top_of_lt hlt with t ht
    exact ⟨t, rfl, hlt⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    ((pathFiltration α).le t _
      ((isStoppingTime_firstHitTime U_forb).measurableSet_eq_of_countable t)).inter
      ((pathFiltration α).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t))

/-- Sub-unit bound `S_π(i) + T_π(i) ≤ 1` holding unconditionally for all policies and states. -/
theorem safetyFun_add_targetHitFun_le_one (P_c : X → U → PMF X) (U_forb E : Set X)
    (π : Policy X U) (i : X) :
    safetyFun P_c U_forb E π i + targetHitFun P_c U_forb E π i ≤ 1 := by
  rw [safetyFun_eq_chainPointLaw_real, targetHitFun_def, safetyFun_eq_chainPointLaw_real]
  have hdisj : Disjoint {w : ℕ → X | firstHitTime U_forb w < firstHitTime E w}
      {w : ℕ → X | firstHitTime E w < firstHitTime U_forb w} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; exact lt_asymm h1 h2
  rw [← measureReal_union hdisj (measurableSet_firstHitTime_lt E U_forb)]
  exact measureReal_le_one

/-- Hitting probability partition `S_π(i) + T_π(i) = 1` on `H = (U_forb ∪ E)ᶜ` (line 990). -/
theorem safetyFun_add_targetHitFun_eq_one (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 + targetHitFun P_c U_forb E π i.1 = 1 := by
  let μ := chainPointLaw (inducedTransition P_c π) i.1
  let A : Set (ℕ → X) := {w | firstHitTime U_forb w < firstHitTime E w}
  let B : Set (ℕ → X) := {w | firstHitTime E w < firstHitTime U_forb w}
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ h1 h2 ↦ by
    simp only [A, B, Set.mem_ofPred_eq] at h1 h2; exact lt_asymm h1 h2
  have hAm : MeasurableSet A := measurableSet_firstHitTime_lt U_forb E
  have hBm : MeasurableSet B := measurableSet_firstHitTime_lt E U_forb
  have hsub : (A ∪ B)ᶜ ⊆ {w : ℕ → X | ∀ t : ℕ, w t ∈ (U_forb ∪ E)ᶜ} := by
    intro w hw t ht
    simp only [A, B, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hw
    have heq : firstHitTime U_forb w = firstHitTime E w := le_antisymm hw.2 hw.1
    have hnot_mem : ∀ {S₁ S₂ : Set X}, Disjoint S₁ S₂ →
        firstHitTime S₁ w = firstHitTime S₂ w → ∀ s, w s ∉ S₁ := fun {S₁ S₂} hS heqS s hs₁ ↦ by
      have hne : firstHitTime S₁ w ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (firstHitTime_le_iff.2 ⟨s, le_rfl, hs₁⟩)
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hne
      have hm₁ := stoppedValue_firstHitTime_mem (A := S₁) (ω := w) hne
      rw [stoppedValue_of_eq hk.symm] at hm₁
      have hm₂ := stoppedValue_firstHitTime_mem (A := S₂) (ω := w) (heqS ▸ hne)
      rw [stoppedValue_of_eq (heqS.symm.trans hk.symm)] at hm₂
      exact hS.notMem_of_mem_left hm₁ hm₂
    rcases ht with htU | htE
    · exact hnot_mem hUE heq t htU
    · exact hnot_mem hUE.symm heq.symm t htE
  have hcomp : μ (A ∪ B)ᶜ = 0 :=
    measure_mono_null hsub ((isTabooTransientOn_iff _ _).1 hT i.1 i.2)
  have h1 : μ (A ∪ B) = 1 := by
    have hc := measure_add_measure_compl (hAm.union hBm) (μ := μ)
    rw [hcomp, add_zero, measure_univ] at hc; exact hc
  rw [safetyFun_eq_chainPointLaw_real, targetHitFun_def, safetyFun_eq_chainPointLaw_real]
  change μ.real A + μ.real B = 1
  rw [← measureReal_union hdisj hBm, measureReal_def, h1, ENNReal.toReal_one]

/-- Algebraic slack identity `S_π(i) - p = (1 - p) S_π(i) - p T_π(i)` (Section X, line 994). -/
theorem safetyFun_sub_eq_one_sub_mul_sub_mul_targetHitFun (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 - p =
      (1 - p) * safetyFun P_c U_forb E π i.1 - p * targetHitFun P_c U_forb E π i.1 := by
  have hTar : targetHitFun P_c U_forb E π i.1 = 1 - safetyFun P_c U_forb E π i.1 := by
    linarith [safetyFun_add_targetHitFun_eq_one P_c hUE π hT i]
  rw [hTar]; ring

/-- Exact odds characterization of `p`-safety: for `p < 1`,
`S_π ≤ p 1_H ↔ S_π ≤ (p / (1 - p)) T_π` on `H = (U_forb ∪ E)ᶜ` (Section X, line 998). -/
theorem mem_safePolicies_iff_le_div_targetHitFun {P_c : X → U → PMF X} {U_forb E : Set X}
    (hUE : Disjoint U_forb E) {p : ℝ} (hp1 : p < 1) {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔ ∀ i : ↥(U_forb ∪ E)ᶜ,
      safetyFun P_c U_forb E π i.1 ≤ (p / (1 - p)) * targetHitFun P_c U_forb E π i.1 := by
  rw [mem_safePolicies_iff]
  have hpos : 0 < 1 - p := sub_pos.2 hp1
  have hiff : ∀ i : ↥(U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i.1 ≤ p ↔
      safetyFun P_c U_forb E π i.1 ≤ (p / (1 - p)) * targetHitFun P_c U_forb E π i.1 := fun i ↦ by
    have hTar : targetHitFun P_c U_forb E π i.1 = 1 - safetyFun P_c U_forb E π i.1 := by
      linarith [safetyFun_add_targetHitFun_eq_one P_c hUE π hT i]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, hTar]
    have hid : safetyFun P_c U_forb E π i.1 * (1 - p) -
        p * (1 - safetyFun P_c U_forb E π i.1) = safetyFun P_c U_forb E π i.1 - p := by ring
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun h i ↦ (hiff i).1 (h i.1 i.2), fun h x hx ↦ (hiff ⟨x, hx⟩).2 (h ⟨x, hx⟩)⟩
end PartitionIdentities

section RepairedLemma5
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Monotonicity of Green kernel propagates `K_π ≤ q L_π` to `S_π ≤ q T_π` without
transience assumptions (Section X, line 968). -/
theorem safetyFun_le_smul_targetHitFun_of_isRelativelySafe {P_c : X → U → PMF X}
    {U_forb E : Set X} {q : ℝ} {π : Policy X U}
    (hUE : Disjoint U_forb E) (hq : IsRelativelySafe P_c U_forb E q π) (i : ↥(U_forb ∪ E)ᶜ) :
    safetyFun P_c U_forb E π i.1 ≤ q * targetHitFun P_c U_forb E π i.1 := by
  let H := (U_forb ∪ E)ᶜ
  let P := inducedTransition P_c π
  rw [safetyFun_eq_tsum_mdpGreenKernel P_c hUE π i,
    targetHitFun_eq_tsum_mdpGreenKernel P_c hUE π i]
  have hsK : Summable fun m : ↥H ↦
      mdpGreenKernel P_c H π i m * forbiddenStepVec P_c U_forb H π m := by
    refine (summable_greenKernel_mul_subtype P U_forb E i).congr fun m ↦ ?_
    rw [mdpGreenKernel_def, forbiddenStepVec_eq_tsum_inducedTransition]
  have hsL : Summable fun m : ↥H ↦
      mdpGreenKernel P_c H π i m * targetStepVec P_c E H π m := by
    let e : ↥(E ∪ U_forb)ᶜ ≃ ↥H :=
      ⟨fun j ↦ ⟨j.1, by simpa only [Set.union_comm] using j.2⟩,
       fun j ↦ ⟨j.1, by simpa only [Set.union_comm] using j.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine (e.summable_iff (f := fun m : ↥H ↦
      mdpGreenKernel P_c H π i m * targetStepVec P_c E H π m)).1 ?_
    refine (summable_greenKernel_mul_subtype P E U_forb (e.symm i)).congr fun m ↦ ?_
    congr 1
    · simp only [mdpGreenKernel_def, greenKernel_def, tabooKernelPow_def]
      congr 4; ext ω; simp only [H, Set.mem_compl_iff, Set.mem_union, or_comm]; rfl
    · rw [targetStepVec_eq_tsum_inducedTransition]; rfl
  have hle : ∀ m : ↥H, mdpGreenKernel P_c H π i m * forbiddenStepVec P_c U_forb H π m ≤
      q * (mdpGreenKernel P_c H π i m * targetStepVec P_c E H π m) := fun m ↦ by
    have hm := (isRelativelySafe_iff_forall _ _ _ _ _).1 hq m
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hm (mdpGreenKernel_nonneg P_c H π i m)
  exact (hsK.tsum_le_tsum hle (hsL.mul_left q)).trans_eq tsum_mul_left

/-- **Lemma 5** (repaired sufficiency under taboo transience, Section X, lines 974–1000):
for `p < 1`, `(p / (1 - p))`-relative safety implies `p`-safety. -/
theorem mem_safePolicies_of_isRelativelySafe_div {P_c : X → U → PMF X} {U_forb E : Set X}
    (hUE : Disjoint U_forb E) {p : ℝ} (hp1 : p < 1)
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hrel : IsRelativelySafe P_c U_forb E (p / (1 - p)) π) :
    π ∈ safePolicies P_c U_forb E p :=
  (mem_safePolicies_iff_le_div_targetHitFun hUE hp1 hT).2
    (safetyFun_le_smul_targetHitFun_of_isRelativelySafe hUE hrel)

/-- Repaired Lemma 5 without transience for `0 ≤ p < 1`:
`(p / (1 - p))`-relative safety implies `p`-safety using `S_π + T_π ≤ 1`. -/
theorem mem_safePolicies_of_isRelativelySafe_div_of_nonneg {P_c : X → U → PMF X}
    {U_forb E : Set X} (hUE : Disjoint U_forb E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {π : Policy X U} (hrel : IsRelativelySafe P_c U_forb E (p / (1 - p)) π) :
    π ∈ safePolicies P_c U_forb E p := by
  rw [mem_safePolicies_iff]; intro i hi
  have hle := safetyFun_le_smul_targetHitFun_of_isRelativelySafe hUE hrel ⟨i, hi⟩
  have hsum := safetyFun_add_targetHitFun_le_one P_c U_forb E π i
  have hpos : 0 < 1 - p := sub_pos.2 hp1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at hle
  have hmul : p * targetHitFun P_c U_forb E π i ≤ p * (1 - safetyFun P_c U_forb E π i) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0
  linarith

/-- **Lemma 5** (repaired sufficiency under transience, Section X, lines 974–1000). -/
theorem lemma_safe_of_isRelativelySafe {P_c : X → U → PMF X} {U_forb E : Set X}
    (hUE : Disjoint U_forb E) {p : ℝ} (hp1 : p < 1)
    {π : Policy X U} (hT : IsTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hrel : IsRelativelySafe P_c U_forb E (p / (1 - p)) π) :
    π ∈ safePolicies P_c U_forb E p :=
  mem_safePolicies_of_isRelativelySafe_div hUE hp1 hT.isTabooTransientOn hrel

/-- Direct `q`-parameterized corollary: for `0 ≤ q`, `q`-relative safety implies
`(q / (1 + q))`-safety unconditionally without transience. -/
theorem mem_safePolicies_div_of_isRelativelySafe {P_c : X → U → PMF X} {U_forb E : Set X}
    (hUE : Disjoint U_forb E) {q : ℝ} (hq : 0 ≤ q)
    {π : Policy X U} (hrel : IsRelativelySafe P_c U_forb E q π) :
    π ∈ safePolicies P_c U_forb E (q / (1 + q)) := by
  have h1q : 0 < 1 + q := by linarith
  have hp0 : 0 ≤ q / (1 + q) := by positivity
  have hp1 : q / (1 + q) < 1 := (div_lt_one h1q).2 (by linarith)
  have hratio : (q / (1 + q)) / (1 - q / (1 + q)) = q := by
    have hne : 1 + q ≠ 0 := ne_of_gt h1q; field_simp; ring
  rw [← hratio] at hrel
  exact mem_safePolicies_of_isRelativelySafe_div_of_nonneg hUE hp0 hp1 hrel

/-- When `H = (U_forb ∪ E)ᶜ` is subsingleton, `p`-safety iff `(p / (1 - p))`-relative safety. -/
theorem isRelativelySafe_iff_mem_safePolicies_of_subsingleton {P_c : X → U → PMF X}
    {U_forb E : Set X} (hUE : Disjoint U_forb E)
    [Subsingleton ↥(U_forb ∪ E)ᶜ] {p : ℝ} (hp1 : p < 1) {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔ IsRelativelySafe P_c U_forb E (p / (1 - p)) π := by
  classical
  refine ⟨fun hsafe ↦ (isRelativelySafe_iff_forall _ _ _ _ _).2 fun i ↦ ?_,
    mem_safePolicies_of_isRelativelySafe_div hUE hp1 hT⟩
  let H := (U_forb ∪ E)ᶜ
  have hS := safetyFun_eq_tsum_mdpGreenKernel P_c hUE π i
  have hTar := targetHitFun_eq_tsum_mdpGreenKernel P_c hUE π i
  rw [tsum_eq_single i fun j hj ↦ False.elim (hj (Subsingleton.elim j i))] at hS hTar
  have hG1 : 1 ≤ mdpGreenKernel P_c H π i i := by
    rw [mdpGreenKernel_def, greenKernel_def]
    have h0 := (hT.summable_tabooKernelPow i i).le_tsum 0 fun _ _ ↦
      tabooKernelPow_nonneg _ _ _ _ _
    rwa [tabooKernelPow_zero, ite_eq_left rfl] at h0
  have hineq := (mem_safePolicies_iff_le_div_targetHitFun hUE hp1 hT).1 hsafe i
  rw [hS, hTar, mul_left_comm] at hineq
  exact (mul_le_mul_iff_right₀ (lt_of_lt_of_le zero_lt_one hG1)).1 (by linarith)

end RepairedLemma5

private def pmfOfReal {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : α, w a = 1) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal (w a), by
    have h1 : ∑ a : α, ENNReal.ofReal (w a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw0 a), hw1, ENNReal.ofReal_one]
    simpa [h1] using hasSum_fintype (fun a : α ↦ ENNReal.ofReal (w a))⟩

private theorem pmfOfReal_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) (a : α) :
    (pmfOfReal w hw0 hw1 a).toReal = w a := ENNReal.toReal_ofReal (hw0 a)

private theorem transitionMatrix_pow_eq_tabooMatrix_pow_of_no_reentry
    {X : Type*} [Fintype X] [DecidableEq X] (P : X → PMF X) (H : Set X) [Fintype H]
    (hno : ∀ x ∉ H, ∀ y ∈ H, (P x y).toReal = 0) (k : ℕ) (i j : H) :
    (transitionMatrix P ^ k) i.1 j.1 = (tabooMatrix P H ^ k) i j := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← sum_subtype_eq_sum_of_eq_zero H
      (fun y ↦ (transitionMatrix P ^ k) i.1 y * transitionMatrix P y j.1)
      (fun y hy ↦ by rw [transitionMatrix_apply, hno y hy j.1 j.2, mul_zero])]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [ih m, transitionMatrix_apply, tabooMatrix_apply]

private theorem isTransientOn_of_tabooMatrix_pow_eq_zero
    {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    (P : X → PMF X) (H : Set X) [Fintype H] {N : ℕ}
    (hno : ∀ x ∉ H, ∀ y ∈ H, (P x y).toReal = 0) (hnil : tabooMatrix P H ^ N = 0) :
    IsTransientOn P H := by
  cases nonempty_fintype X; rw [isTransientOn_iff]; intro i hi
  have hsub : {ω : ℕ → X | ∃ᶠ t in atTop, ω t ∈ H} ⊆
      ⋃ (m : ℕ) (j : H), {ω : ℕ → X | ω (N + m) = j.1} := fun ω hfreq ↦ by
    obtain ⟨t, htN, htH⟩ := Filter.Frequently.forall_exists_of_atTop hfreq N
    exact Set.mem_iUnion.2 ⟨t - N, Set.mem_iUnion.2 ⟨⟨ω t, htH⟩, by simp [Nat.add_sub_of_le htN]⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ measure_iUnion_null fun j ↦ ?_)
  have hpow0 : (tabooMatrix P H ^ (N + m)) ⟨i, hi⟩ j = 0 := by
    rw [pow_add, hnil, zero_mul, Matrix.zero_apply]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 <| by
    rw [chainPointLaw_real_eval_eq_transitionMatrix_pow,
      transitionMatrix_pow_eq_tabooMatrix_pow_of_no_reentry P H hno (N + m) ⟨i, hi⟩ j, hpow0]

/-- **Discrepancy 4 counterexample** (Section X, Lemma 5 `"only if"` direction):
on a 4-state (`Fin 4`), 1-action (`Unit`) Markov chain with `U_forb = {2}`, `E = {3}`, and
`H = {0, 1}` (`0 → 3` w.p. `1`, `1 → (3/4) δ_0 + (1/4) δ_2`, and `2, 3` absorbing), `π` is
transient on `H` and `(1/2)`-safe (`S_π = (0, 1/4) ≤ 1/2`), yet fails to be `q`-relatively safe
for `q = (1/2) / (1 - 1/2) = 1` and for every `q ≥ 0` (`K_π(1) = 1/4 > 0 = q L_π(1)`). -/
theorem discrepancy_lemma5_only_if_counterexample :
    ∃ (P_c : Fin 4 → Unit → PMF (Fin 4)) (π : Policy (Fin 4) Unit),
      let U_forb : Set (Fin 4) := {2}; let E : Set (Fin 4) := {3}; let H := (U_forb ∪ E)ᶜ
      Disjoint U_forb E ∧ IsTransientOn (inducedTransition P_c π) H ∧
      (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧ π ∈ safePolicies P_c U_forb E (1 / 2) ∧
      ¬ IsRelativelySafe P_c U_forb E ((1 / 2 : ℝ) / (1 - 1 / 2)) π ∧
      ∀ q : ℝ, 0 ≤ q → ¬ IsRelativelySafe P_c U_forb E q π := by
  classical
  let w₁ : Fin 4 → ℝ := fun y ↦ if y = 0 then 3 / 4 else if y = 2 then 1 / 4 else 0
  have hw₁0 : ∀ y : Fin 4, 0 ≤ w₁ y := fun y ↦ by fin_cases y <;> norm_num [w₁]
  have hw₁1 : ∑ y : Fin 4, w₁ y = 1 := by simp [Fin.sum_univ_four, w₁]; norm_num
  let P_c : Fin 4 → Unit → PMF (Fin 4) := fun x _ ↦
    match x with
    | 0 => PMF.pure 3 | 1 => pmfOfReal w₁ hw₁0 hw₁1 | 2 => PMF.pure 2 | 3 => PMF.pure 3
  let π : Policy (Fin 4) Unit := purePolicy (fun _ ↦ ())
  let U_forb : Set (Fin 4) := {2}; let E : Set (Fin 4) := {3}; let H := (U_forb ∪ E)ᶜ
  have hUE : Disjoint U_forb E := by simp [U_forb, E]
  have hmemH : ∀ x : Fin 4, x ∈ H ↔ x = 0 ∨ x = 1 :=
    fun x ↦ by fin_cases x <;> simp [H, U_forb, E]
  have hno : ∀ x ∉ H, ∀ y ∈ H, (inducedTransition P_c π x y).toReal = 0 := by
    intro x hx y hy; dsimp only [π]; rw [inducedTransition_purePolicy]; rw [hmemH] at hx hy
    fin_cases x <;> fin_cases y <;> simp_all [P_c, PMF.pure_apply]
  have hnil : tabooMatrix (inducedTransition P_c π) H ^ 2 = 0 := by
    ext i j; rw [sq, Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [tabooMatrix_apply, tabooMatrix_apply]; dsimp only [π]
    rw [inducedTransition_purePolicy, inducedTransition_purePolicy]
    rcases (hmemH i.1).1 i.2 with hi | hi <;> rcases (hmemH m.1).1 m.2 with hm | hm <;>
      rcases (hmemH j.1).1 j.2 with hj | hj
    all_goals simp [hi, hm, hj, P_c, PMF.pure_apply, pmfOfReal_apply_toReal, w₁]
  have hTrans := isTransientOn_of_tabooMatrix_pow_eq_zero (inducedTransition P_c π) H hno hnil
  have hfp := (lemma_matrixSafety P_c hUE π hTrans).2.1
  let s₀ : ↥H := ⟨0, (hmemH 0).2 (Or.inl rfl)⟩; let s₁ : ↥H := ⟨1, (hmemH 1).2 (Or.inr rfl)⟩
  have hH_cases : ∀ m : ↥H, m = s₀ ∨ m = s₁ := fun m ↦
    ((hmemH m.1).1 m.2).imp Subtype.ext Subtype.ext
  let k₂ : ↥U_forb := ⟨2, Set.mem_singleton 2⟩
  have hK1 : ∑ k : ↥U_forb, (inducedTransition P_c π s₁.1 k.1).toReal = 1 / 4 := by
    rw [Finset.sum_eq_single k₂ (fun k _ hk ↦ False.elim (hk (Subtype.ext (show k.1 = k₂.1 from
      Set.mem_singleton_iff.1 k.2)))) (fun h ↦ False.elim (h (Finset.mem_univ k₂)))]
    dsimp only [π, s₁, k₂]; rw [inducedTransition_purePolicy]
    simp [P_c, pmfOfReal_apply_toReal, w₁]
  have hS0 : safetyFun P_c U_forb E π 0 = 0 := by
    have h0 := congrFun hfp s₀
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, forbiddenStepVec_eq_sum_inducedTransition] at h0
    have hQ0 : ∑ j : ↥H, mdpTabooMatrix P_c H π s₀ j * safetyFun P_c U_forb E π j.1 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [mdpTabooMatrix_apply]; dsimp only [π]; rw [inducedTransition_purePolicy]
        rcases hH_cases j with rfl | rfl <;> simp [s₀, s₁, P_c, PMF.pure_apply]
    have hK0 : ∑ k : ↥U_forb, (inducedTransition P_c π s₀.1 k.1).toReal = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : k.1 = 2 := Set.mem_singleton_iff.1 k.2
        dsimp only [π, s₀]; rw [inducedTransition_purePolicy, hk]; simp [P_c, PMF.pure_apply]
    change safetyFun P_c U_forb E π 0 = _ at h0; linarith
  have hS1 : safetyFun P_c U_forb E π 1 = 1 / 4 := by
    have h1 := congrFun hfp s₁
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, forbiddenStepVec_eq_sum_inducedTransition] at h1
    have hQ1 : ∑ j : ↥H, mdpTabooMatrix P_c H π s₁ j * safetyFun P_c U_forb E π j.1 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rcases hH_cases j with rfl | rfl
        · simp [s₀, hS0]
        · rw [mdpTabooMatrix_apply]; dsimp only [π, s₁]; rw [inducedTransition_purePolicy]
          simp [P_c, pmfOfReal_apply_toReal, w₁]
    change safetyFun P_c U_forb E π 1 = _ at h1; linarith
  have hnot_rel : ∀ q : ℝ, ¬ IsRelativelySafe P_c U_forb E q π := fun q hrel ↦ by
    have hb := (isRelativelySafe_iff_forall P_c U_forb E q π).1 hrel s₁
    rw [forbiddenStepVec_eq_sum_inducedTransition, targetStepVec_eq_sum_inducedTransition] at hb
    have hL1 : ∑ e : ↥E, (inducedTransition P_c π s₁.1 e.1).toReal = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        have he : e.1 = 3 := Set.mem_singleton_iff.1 e.2
        dsimp only [π, s₁]; rw [inducedTransition_purePolicy, he]
        simp [P_c, pmfOfReal_apply_toReal, w₁]
    rw [hK1, hL1, mul_zero] at hb; linarith
  refine ⟨P_c, π, hUE, hTrans, by norm_num, ?_, hnot_rel _, fun q _ ↦ hnot_rel q⟩
  rw [mem_safePolicies_iff]; intro i hi
  rcases (hmemH i).1 hi with rfl | rfl <;> linarith

/-! ### Section X.4: Relative-Safe Dynamic Programming -/

section RelSafeDP

/-- Optimal reach-avoid cost over `q`-relatively safe policies `\overline{Π}_q` (Section X). -/
def relSafeOptimalValue {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (q : ℝ) (i : X) : ℝ :=
  ⨅ π : ↥(relativelySafePolicies P_c U_forb E q), reachAvoidCost P_c ρ U_forb E π.1 i
/-- Unfolding identity for `relSafeOptimalValue`. -/
theorem relSafeOptimalValue_def {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (q : ℝ) (i : X) :
    relSafeOptimalValue P_c ρ U_forb E q i =
      ⨅ π : ↥(relativelySafePolicies P_c U_forb E q),
        reachAvoidCost P_c ρ U_forb E π.1 i := by rfl

/-- Relative-safe Bellman operator on `H = (U_forb ∪ E)ᶜ` (Section X, lines 1015–1020). -/
def relSafeBellmanOp {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (U_forb E : Set X) [Fintype ↥(U_forb ∪ E)ᶜ] (q : ℝ)
    (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  ⨅ π : ↥(relativelySafePolicies P_c U_forb E q),
    (stageCostVec ρ (U_forb ∪ E)ᶜ π.1 + mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π.1 *ᵥ V) i
/-- Unfolding identity for `relSafeBellmanOp`. -/
theorem relSafeBellmanOp_def {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (U_forb E : Set X) [Fintype ↥(U_forb ∪ E)ᶜ] (q : ℝ)
    (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    relSafeBellmanOp P_c ρ U_forb E q V i =
      ⨅ π : ↥(relativelySafePolicies P_c U_forb E q),
        (stageCostVec ρ (U_forb ∪ E)ᶜ π.1 + mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π.1 *ᵥ V) i := by rfl

private theorem rectBellmanOp_localRelSafeActions_eq_relSafeBellmanOp {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Fintype ↥(U_forb ∪ E)ᶜ] (q : ℝ) (V : ↥(U_forb ∪ E)ᶜ → ℝ) :
    rectBellmanOp P_c (fun u j ↦ ρ u j.1) (localRelSafeActions P_c U_forb E q) V =
      relSafeBellmanOp P_c ρ U_forb E q V := by
  ext i; rw [rectBellmanOp_def, relSafeBellmanOp_def]
  have hrect_eq := relativelySafePolicies_eq_rectPolicySet P_c U_forb E q
  let e : ↥(rectPolicySet (localRelSafeActions P_c U_forb E q)) ≃
      ↥(relativelySafePolicies P_c U_forb E q) :=
    ⟨fun π ↦ ⟨π.1, hrect_eq.symm ▸ π.2⟩, fun π ↦ ⟨π.1, hrect_eq ▸ π.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact e.iInf_congr fun π ↦ by dsimp [e]; simp [stageCostVec_apply, policyMatrix_apply]

/-- Local action-simplex reduction of `relSafeBellmanOp`. -/
theorem relSafeBellmanOp_eq_iInf_pmf {X U : Type*} [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) [Fintype ↥(U_forb ∪ E)ᶜ] (q : ℝ)
    (hSne : ∀ i : ↥(U_forb ∪ E)ᶜ, (localRelSafeActions P_c U_forb E q i).Nonempty)
    (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    relSafeBellmanOp P_c ρ U_forb E q V i =
      ⨅ p : ↥(localRelSafeActions P_c U_forb E q i), ∑ u : U, (p.1 u).toReal *
        (ρ u i.1 + ∑ j : ↥(U_forb ∪ E)ᶜ, (P_c i.1 u j.1).toReal * V j) := by
  rw [← rectBellmanOp_localRelSafeActions_eq_relSafeBellmanOp,
    rectBellmanOp_eq_iInf_pmf P_c (fun u j ↦ ρ u j.1) hSne V i]

/-- **Relative-Safe Dynamic Programming Theorem** (Section X, lines 1013–1022):
unique Bellman fixed point, optimal `q`-relatively safe attainment, value-iteration convergence
from all `V₀`, and LP greatest-subsolution characterization for `relSafeOptimalValue`. -/
theorem relSafeBellman_spec {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite X] [DecidableEq X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    [Nonempty U] (P_c : X → U → PMF X) (ρ : U → X → ℝ) {U_forb E : Set X}
    [Fintype ↥(U_forb ∪ E)ᶜ] {q : ℝ}
    (hne : (relativelySafePolicies P_c U_forb E q).Nonempty)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    ((fun i : ↥(U_forb ∪ E)ᶜ ↦ relSafeOptimalValue P_c ρ U_forb E q i.1) =
        relSafeBellmanOp P_c ρ U_forb E q
          (fun i : ↥(U_forb ∪ E)ᶜ ↦ relSafeOptimalValue P_c ρ U_forb E q i.1) ∧
      ∀ V : ↥(U_forb ∪ E)ᶜ → ℝ, V = relSafeBellmanOp P_c ρ U_forb E q V →
        V = fun i : ↥(U_forb ∪ E)ᶜ ↦ relSafeOptimalValue P_c ρ U_forb E q i.1) ∧
    (∃ πStar ∈ relativelySafePolicies P_c U_forb E q, ∀ i : X,
      reachAvoidCost P_c ρ U_forb E πStar i = relSafeOptimalValue P_c ρ U_forb E q i) ∧
    (∀ V₀ : ↥(U_forb ∪ E)ᶜ → ℝ,
      Tendsto (fun n ↦ (relSafeBellmanOp P_c ρ U_forb E q)^[n] V₀) atTop
        (𝓝 fun i : ↥(U_forb ∪ E)ᶜ ↦ relSafeOptimalValue P_c ρ U_forb E q i.1)) ∧
    IsGreatest {V : ↥(U_forb ∪ E)ᶜ → ℝ | ∀ π ∈ relativelySafePolicies P_c U_forb E q,
        mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ V ≤ stageCostVec ρ (U_forb ∪ E)ᶜ π}
      (fun i : ↥(U_forb ∪ E)ᶜ ↦ relSafeOptimalValue P_c ρ U_forb E q i.1) := by
  classical
  cases nonempty_fintype X
  let H := (U_forb ∪ E)ᶜ; let S := localRelSafeActions P_c U_forb E q
  have hrect_eq := relativelySafePolicies_eq_rectPolicySet P_c U_forb E q
  have hTall : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) H :=
    (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd
  obtain ⟨π₀, hπ₀⟩ := hne
  have hSne : ∀ i : H, (S i).Nonempty := fun i ↦
    ⟨π₀ i.1, (mem_rectPolicySet_iff S π₀).1 (hrect_eq ▸ hπ₀) i⟩
  have hScl := isClosed_image_localRelSafeActions P_c U_forb E q
  have hspec := rectBellmanOp_spec P_c (fun u j ↦ ρ u j.1) hSne hScl hd
  let e : ↥(rectPolicySet S) ≃ ↥(relativelySafePolicies P_c U_forb E q) :=
    ⟨fun π ↦ ⟨π.1, hrect_eq.symm ▸ π.2⟩, fun π ↦ ⟨π.1, hrect_eq ▸ π.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hopt_eq : (fun i : H ↦ relSafeOptimalValue P_c ρ U_forb E q i.1) = fun i : H ↦
      ⨅ π : ↥(rectPolicySet S),
        (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * ρ u j.1) i := by
    ext i; rw [relSafeOptimalValue_def]; refine (e.iInf_congr fun π ↦ ?_).symm; dsimp [e]
    have hπ := congrFun (reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (hTall π.1) hρUE) i
    simpa [stageCostVec_def, policyMatrix_apply] using hπ
  have hbell_eq := funext (rectBellmanOp_localRelSafeActions_eq_relSafeBellmanOp P_c ρ U_forb E q)
  have hset_eq : {V : H → ℝ | ∀ π ∈ relativelySafePolicies P_c U_forb E q,
        mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π} =
      {V : H → ℝ | ∀ π ∈ rectPolicySet S,
        mdpLaplacian P_c H π *ᵥ V ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * ρ u j.1} := by
    ext V; simp only [Set.mem_ofPred_eq, hrect_eq]
    exact forall₂_congr fun π _ ↦ by simp [stageCostVec_def, policyMatrix_apply]
  refine ⟨⟨?_, fun V hV ↦ ?_⟩, ?_, fun V₀ ↦ ?_, ?_⟩
  · rw [hopt_eq, ← hbell_eq]; exact hspec.1.1
  · rw [hopt_eq]; exact hspec.1.2 V (by rwa [hbell_eq])
  · obtain ⟨πStar, hπStar_rect, hπStar_att⟩ := hspec.2.1
    have hπStar : πStar ∈ relativelySafePolicies P_c U_forb E q := hrect_eq.symm ▸ hπStar_rect
    have : Nonempty ↥(relativelySafePolicies P_c U_forb E q) := ⟨⟨πStar, hπStar⟩⟩
    refine ⟨πStar, hπStar, fun i ↦ ?_⟩
    by_cases hi : i ∈ U_forb ∪ E
    · rw [reachAvoidCost_eq_zero_of_mem_union P_c hρUE πStar hi, relSafeOptimalValue_def]
      simp_rw [reachAvoidCost_eq_zero_of_mem_union P_c hρUE _ hi]
      exact (ciInf_const (a := (0 : ℝ))).symm
    · have h1 :=
        congrFun (reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (hTall πStar) hρUE) ⟨i, hi⟩
      have h2 := congrFun (hopt_eq.trans hπStar_att) ⟨i, hi⟩
      exact h1.trans (by simpa [stageCostVec_def, policyMatrix_apply] using h2.symm)
  · rw [hopt_eq, ← hbell_eq]; exact hspec.2.2.1 V₀
  · rw [hopt_eq, hset_eq]; exact hspec.2.2.2

/-- Under `p < 1`, taboo transience, and nonnegative stage rewards, the `(p / (1 - p))`-relative-
safe optimal value upper-bounds `constrainedOptimalValue P_c ρ U_forb E p`. -/
theorem constrainedOptimalValue_le_relSafeOptimalValue {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) {p : ℝ} (hp1 : p < 1)
    (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hne : (relativelySafePolicies P_c U_forb E (p / (1 - p))).Nonempty) (i : X) :
    constrainedOptimalValue P_c ρ U_forb E p i ≤
      relSafeOptimalValue P_c ρ U_forb E (p / (1 - p)) i := by
  have : Nonempty ↥(relativelySafePolicies P_c U_forb E (p / (1 - p))) := hne.to_subtype
  have hbd : BddBelow (Set.range fun π : ↥(safePolicies P_c U_forb E p) ↦
      reachAvoidCost P_c ρ U_forb E π.1 i) :=
    ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg P_c hρ U_forb E π.1 i⟩
  rw [constrainedOptimalValue_def, relSafeOptimalValue_def]
  exact le_ciInf fun π ↦ ciInf_le hbd ⟨π.1,
    mem_safePolicies_of_isRelativelySafe_div hUE hp1 (hT π.1)
      ((mem_relativelySafePolicies_iff _ _ _ _ _).1 π.2)⟩

/-- Unconditional bound without transience when `0 ≤ p < 1`: the `(p / (1 - p))`-relative-safe
optimal value upper-bounds `constrainedOptimalValue P_c ρ U_forb E p`. -/
theorem constrainedOptimalValue_le_relSafeOptimalValue_of_nonneg {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hne : (relativelySafePolicies P_c U_forb E (p / (1 - p))).Nonempty) (i : X) :
    constrainedOptimalValue P_c ρ U_forb E p i ≤
      relSafeOptimalValue P_c ρ U_forb E (p / (1 - p)) i := by
  have : Nonempty ↥(relativelySafePolicies P_c U_forb E (p / (1 - p))) := hne.to_subtype
  have hbd : BddBelow (Set.range fun π : ↥(safePolicies P_c U_forb E p) ↦
      reachAvoidCost P_c ρ U_forb E π.1 i) :=
    ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg P_c hρ U_forb E π.1 i⟩
  rw [constrainedOptimalValue_def, relSafeOptimalValue_def]
  exact le_ciInf fun π ↦ ciInf_le hbd ⟨π.1,
    mem_safePolicies_of_isRelativelySafe_div_of_nonneg hUE hp0 hp1
      ((mem_relativelySafePolicies_iff _ _ _ _ _).1 π.2)⟩

private theorem ennreal_hasSum_toReal_rs {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

private def fin3RelSafetyPMF (u : ℕ) : PMF (Fin 3) :=
  ⟨fun y ↦ if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
      if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0, by
    have hsum : (∑ y : Fin 3, if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
        if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.reduceEq, ↓reduceIte, zero_add]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num [show (1 : ℝ) + (u + 1) = u + 2 by ring,
        div_self (by positivity : (u : ℝ) + 2 ≠ 0)]
    simpa only [hsum] using hasSum_fintype
      (fun y : Fin 3 ↦ if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
        if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0)⟩

private lemma fin3RelSafetyPMF_one (u : ℕ) :
    fin3RelSafetyPMF u 1 = ENNReal.ofReal (1 / ((u : ℝ) + 2)) := by
  dsimp only [fin3RelSafetyPMF, DFunLike.coe]; simp

private lemma fin3RelSafetyPMF_two (u : ℕ) :
    fin3RelSafetyPMF u 2 = ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) := by
  dsimp only [fin3RelSafetyPMF, DFunLike.coe]; simp

private lemma fin3RelSafetyPMF_zero (u : ℕ) : fin3RelSafetyPMF u 0 = 0 := by
  dsimp only [fin3RelSafetyPMF, DFunLike.coe]; simp

private def natHalfLadderRelPMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = n + 2 then ENNReal.ofReal (1 / 2) else 0) +
      if y = 0 then ENNReal.ofReal (1 / 2) else 0, by
    have h1 : HasSum (fun y : ℕ ↦ if y = n + 2 then ENNReal.ofReal (1 / 2) else 0)
        (ENNReal.ofReal (1 / 2)) := hasSum_ite_eq _ _
    have h2 : HasSum (fun y : ℕ ↦ if y = 0 then ENNReal.ofReal (1 / 2) else 0)
        (ENNReal.ofReal (1 / 2)) := hasSum_ite_eq _ _
    have hone : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact hone ▸ h1.add h2⟩

private lemma natHalfLadderRelPMF_succ (n : ℕ) :
    natHalfLadderRelPMF n (n + 2) = ENNReal.ofReal (1 / 2) := by
  dsimp only [natHalfLadderRelPMF, DFunLike.coe]; simp

private lemma natHalfLadderRelPMF_eq_zero {n y : ℕ} (hy1 : y ≠ n + 2) (hy2 : y ≠ 0) :
    natHalfLadderRelPMF n y = 0 := by
  dsimp only [natHalfLadderRelPMF, DFunLike.coe]; simp [hy1, hy2]

private lemma natHalfLadderRel_tabooKernelPow (P : ℕ → PMF ℕ)
    {H : Set ℕ} (hH : ∀ x, x ∈ H ↔ x ≠ 0)
    (hstep : ∀ n : ℕ, P (n + 1) = natHalfLadderRelPMF n) :
    ∀ (t a : ℕ) (j : ↥H),
      tabooKernelPow P H t ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ j =
        if j.1 = a + 1 + t then (1 / 2 : ℝ) ^ t else 0 := by
  intro t
  induction t with
  | zero =>
    intro a j
    rw [tabooKernelPow_zero]
    by_cases hja : j.1 = a + 1
    · have hj : (⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ : ↥H) = j := Subtype.ext hja.symm
      subst hj; simp
    · have hj : (⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ : ↥H) ≠ j :=
        fun h ↦ hja (congrArg Subtype.val h).symm
      simp [hj, hja]
  | succ t ih =>
    intro a j
    rw [tabooKernelPow_succ_left]
    have hsingle : ∀ m : ↥H, m ≠ ⟨a + 2, (hH (a + 2)).2 (Nat.succ_ne_zero _)⟩ →
        (P (a + 1) m.1).toReal * tabooKernelPow P H t m j = 0 := fun m hm ↦ by
      have hm0 : m.1 ≠ 0 := (hH m.1).1 m.2
      have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
      rw [hstep a, natHalfLadderRelPMF_eq_zero hma hm0, ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_single ⟨a + 2, (hH (a + 2)).2 (Nat.succ_ne_zero _)⟩ hsingle,
      hstep a, natHalfLadderRelPMF_succ, ENNReal.toReal_ofReal (by norm_num), ih (a + 1) j]
    by_cases hja : j.1 = a + 1 + (t + 1)
    · have hja' : a + 1 + (t + 1) = a + 1 + 1 + t := by omega
      simp [hja, ← hja', pow_succ']
    · have hja' : j.1 ≠ a + 1 + 1 + t := by omega
      simp [hja, hja']

/-- **Infinite-carrier counterexamples for Relative-Safe DP** (Section X):
both `[Finite U]` and `[Finite X]` in `relSafeBellman_spec` are indispensable.
* Part 1 (`X = Fin 3, U = ℕ`): every policy is `1`-relatively safe and transient on `H = {0}`,
  yet `relSafeOptimalValue = 0` is unattained by any policy in `relativelySafePolicies`.
* Part 2 (`X = ℕ, U = Unit`): every policy is `1`-relatively safe and transient with summable
  Green kernel on `H = {1, 2, ...}` and bounded nonnegative stage costs, yet for every `C > 0`,
  `V_C(j) = 2 + C * 2^{j - 1}` solves both the countable relative-safe Bellman fixed-point
  equation and the countable relative-safe LP inequality while strictly exceeding
  `relSafeOptimalValue = 2`. -/
theorem discrepancy_relSafeBellman_infinite_counterexample :
    (∃ (P_c : Fin 3 → ℕ → PMF (Fin 3)) (ρ : ℕ → Fin 3 → ℝ),
      let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
      Disjoint U_forb E ∧ (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H) ∧
      relativelySafePolicies P_c U_forb E 1 = Set.univ ∧
      relSafeOptimalValue P_c ρ U_forb E 1 0 = 0 ∧
      ∀ π ∈ relativelySafePolicies P_c U_forb E 1,
        reachAvoidCost P_c ρ U_forb E π 0 ≠ relSafeOptimalValue P_c ρ U_forb E 1 0) ∧
    (∃ (P_c : ℕ → Unit → PMF ℕ) (ρ : Unit → ℕ → ℝ),
      let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H := (U_forb ∪ E)ᶜ
      Disjoint U_forb E ∧ (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition P_c π) H ∧
        ∀ i : ↥H, Summable (mdpGreenKernel P_c H π i)) ∧
      relativelySafePolicies P_c U_forb E 1 = Set.univ ∧
      (∀ j : ↥H, relSafeOptimalValue P_c ρ U_forb E 1 j.1 = 2) ∧
      ∀ C : ℝ, 0 ≤ C →
        let V : ↥H → ℝ := fun j ↦ 2 + C * (2 : ℝ) ^ (j.1 - 1)
        (∀ j : ↥H, V j = ⨅ π : ↥(relativelySafePolicies P_c U_forb E 1),
          (stageCostKernel ρ H π.1 j + ∑' m : ↥H, mdpTabooMatrix P_c H π.1 j m * V m)) ∧
        (∀ π ∈ relativelySafePolicies P_c U_forb E 1, ∀ j : ↥H,
          V j - ∑' m : ↥H, mdpTabooMatrix P_c H π j m * V m ≤ stageCostKernel ρ H π j) ∧
        (0 < C → ∀ j : ↥H, relSafeOptimalValue P_c ρ U_forb E 1 j.1 < V j)) := by
  classical
  constructor
  · let P_c : Fin 3 → ℕ → PMF (Fin 3) := fun x u ↦ match x with
      | 0 => fin3RelSafetyPMF u | 1 => PMF.pure 1 | 2 => PMF.pure 2
    let ρ : ℕ → Fin 3 → ℝ := fun u x ↦ if x = 0 then 1 / ((u : ℝ) + 1) else 0
    let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
    have hUE : Disjoint U_forb E := by simp [U_forb, E]
    have hρ_nn : ∀ u x, 0 ≤ ρ u x := fun u x ↦ by dsimp only [ρ]; split_ifs <;> positivity
    have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C := ⟨1, fun u x ↦ by
      dsimp only [ρ]; split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
      · norm_num⟩
    have hρUE : ∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0 := fun u x hx ↦ by
      fin_cases x <;> simp_all [U_forb, E, ρ]
    have hH3 : ∀ z : Fin 3, z ∈ H ↔ z = 0 := fun z ↦ by fin_cases z <;> simp [H, U_forb, E]
    have hP0_zero : ∀ (π : Policy (Fin 3) ℕ) (y : Fin 3),
        (inducedTransition P_c π y 0).toReal = 0 := fun π y ↦ by
      rw [inducedTransition_toReal_eq_tsum]; refine (tsum_congr fun u ↦ ?_).trans tsum_zero
      fin_cases y <;> simp [P_c, fin3RelSafetyPMF_zero, PMF.pure_apply]
    have hnull_succ : ∀ (π : Policy (Fin 3) ℕ) (x : Fin 3) (t : ℕ),
        chainPointLaw (inducedTransition P_c π) x {w | w (t + 1) = 0} = 0 := fun π x t ↦ by
      rw [chainPointLaw_def, ← Set.univ_inter {w : ℕ → Fin 3 | w (t + 1) = 0},
        chainLaw_inter_eval_succ (Measure.dirac x) _ (t := t) MeasurableSet.univ 0]
      refine tsum_eq_zero_iff.2 fun y ↦ ?_
      have hy0 : inducedTransition P_c π y 0 = 0 :=
        ((@ENNReal.toReal_eq_zero_iff _).1 (hP0_zero π y)).resolve_right (PMF.apply_ne_top _ _)
      rw [hy0, mul_zero]
    have hTrans : ∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H := fun π ↦ by
      rw [isTransientOn_iff]; intro x _
      have hsub : {w : ℕ → Fin 3 | ∃ᶠ t in atTop, w t ∈ H} ⊆
          ⋃ t : ℕ, {w : ℕ → Fin 3 | w (t + 1) = 0} := fun w hw ↦ by
        obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw 1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
        exact Set.mem_iUnion.2 ⟨m, by simpa [Nat.add_comm] using (hH3 _).1 htH⟩
      exact measure_mono_null hsub (measure_iUnion_null fun t ↦ hnull_succ π x t)
    have hrel_univ : relativelySafePolicies P_c U_forb E 1 = Set.univ := by
      ext π; simp only [Set.mem_univ, iff_true, mem_relativelySafePolicies_iff,
        isRelativelySafe_iff_forall]
      intro i
      have hi0 : i.1 = 0 := (hH3 i.1).1 i.2
      have hsum_step : ∀ S : Set (Fin 3), Summable fun u : ℕ ↦
          policyMatrix π i.1 u * ∑' x : S, (P_c i.1 u x.1).toReal := fun S ↦
        (summable_policyMatrix_row π i.1).of_nonneg_of_le
          (fun u ↦ mul_nonneg (policyMatrix_nonneg _ _ _)
            (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg))
          fun u ↦ mul_le_of_le_one_right (policyMatrix_nonneg _ _ _)
            (((summable_controlTransition_row P_c i.1 u).comp_injective
              Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
              (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
              (summable_controlTransition_row P_c i.1 u) |>.trans_eq
              (sum_controlTransition_row_tsum P_c i.1 u))
      rw [forbiddenStepVec_apply, targetStepVec_apply, one_mul]
      refine (hsum_step U_forb).tsum_le_tsum
        (fun u ↦ mul_le_mul_of_nonneg_left ?_ (policyMatrix_nonneg π i.1 u)) (hsum_step E)
      rw [hi0, tsum_eq_single ⟨1, Set.mem_singleton 1⟩ fun k hk ↦
          False.elim (hk (Subtype.ext (Set.mem_singleton_iff.1 k.2))),
        tsum_eq_single ⟨2, Set.mem_singleton 2⟩ fun e he ↦
          False.elim (he (Subtype.ext (Set.mem_singleton_iff.1 e.2)))]
      change (fin3RelSafetyPMF u 1).toReal ≤ (fin3RelSafetyPMF u 2).toReal
      rw [fin3RelSafetyPMF_one, fin3RelSafetyPMF_two, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
    let h₀ : ↥H := ⟨0, by simp [H, U_forb, E]⟩
    have hh₀_uniq : ∀ j : ↥H, j = h₀ := fun j ↦ Subtype.ext ((hH3 j.1).1 j.2)
    have hcost : ∀ π : Policy (Fin 3) ℕ,
        reachAvoidCost P_c ρ U_forb E π 0 =
          ∑' u : ℕ, (π 0 u).toReal * (1 / ((u : ℝ) + 1)) := fun π ↦ by
      have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
          (chainPointLaw (inducedTransition P_c π) i.1).real
            {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun i ↦ by
        refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.1 ht)
        have hsub : {w : ℕ → Fin 3 | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} ⊆
            {w : ℕ → Fin 3 | w 1 = 0} := fun w hw ↦
          (hH3 (w 1)).1 (lt_firstHitTime_iff.1 hw 1 (by omega))
        rw [measureReal_def, measure_mono_null hsub (hnull_succ π i.1 0), ENNReal.toReal_zero]
      have hst := stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hρ_bd hρUE π
        hsum_lt h₀
      have hG : mdpGreenKernel P_c H π h₀ h₀ = 1 := by
        rw [mdpGreenKernel_def, greenKernel_def, tsum_eq_single 0 fun t ht ↦ ?_]
        · rw [tabooKernelPow_zero]; simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
          rw [tabooKernelPow_succ_right]
          exact (tsum_congr fun m ↦ by rw [hP0_zero π m.1, mul_zero]).trans tsum_zero
      rw [reachAvoidCost_def,
        show stoppedCost P_c ρ (U_forb ∪ E) π 0 = stoppedCost P_c ρ (U_forb ∪ E) π h₀.1 from rfl,
        hst, tsum_eq_single h₀ fun j hj ↦ False.elim (hj (hh₀_uniq j)), hG, one_mul,
        stageCostKernel_apply]
      exact tsum_congr fun u ↦ by simp [h₀, ρ]
    have hpos : ∀ π : Policy (Fin 3) ℕ, 0 < reachAvoidCost P_c ρ U_forb E π 0 := fun π ↦ by
      rw [hcost π]
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℕ, 0 < (π 0 u₀).toReal := by
        by_contra hno; push Not at hno
        have hz : ∑' u : ℕ, policyMatrix π 0 u = 0 := (tsum_congr fun u ↦ le_antisymm
          (by simpa [policyMatrix_apply] using hno u) (policyMatrix_nonneg π 0 u)).trans tsum_zero
        linarith [sum_policyMatrix_row_tsum π 0]
      have hsumm : Summable fun u : ℕ ↦ (π 0 u).toReal * (1 / ((u : ℝ) + 1)) :=
        (summable_policyMatrix_row π 0).of_nonneg_of_le
          (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)) fun u ↦ by
            rw [policyMatrix_apply]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg
              (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity))
      exact lt_of_lt_of_le (mul_pos hu₀ (by positivity))
        (hsumm.le_tsum u₀ fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
    have hopt : relSafeOptimalValue P_c ρ U_forb E 1 0 = 0 := by
      have : Nonempty ↥(relativelySafePolicies P_c U_forb E 1) := by
        rw [hrel_univ]; exact ⟨⟨purePolicy (fun _ ↦ 0), Set.mem_univ _⟩⟩
      have hpure : ∀ n : ℕ, reachAvoidCost P_c ρ U_forb E (purePolicy (fun _ ↦ n)) 0 =
          1 / ((n : ℝ) + 1) := fun n ↦ by
        rw [hcost, tsum_eq_single n fun u hu ↦ by simp [purePolicy_apply, PMF.pure_apply, hu]]
        simp [purePolicy_apply, PMF.pure_apply]
      have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hge : 0 ≤ relSafeOptimalValue P_c ρ U_forb E 1 0 := by
        rw [relSafeOptimalValue_def]; exact le_ciInf fun π ↦ (hpos π.1).le
      have hbd : BddBelow (Set.range fun π : ↥(relativelySafePolicies P_c U_forb E 1) ↦
          reachAvoidCost P_c ρ U_forb E π.1 0) :=
        ⟨0, by rintro _ ⟨π, rfl⟩; exact (hpos π.1).le⟩
      have hle : relSafeOptimalValue P_c ρ U_forb E 1 0 ≤ 0 := by
        refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        rw [← hpure n, relSafeOptimalValue_def]
        exact ciInf_le hbd ⟨purePolicy (fun _ ↦ n), by simp [hrel_univ]⟩
      exact le_antisymm hle hge
    refine ⟨P_c, ρ, hUE, hρ_nn, hρUE, hTrans, hrel_univ, hopt, fun π _ heq ↦ ?_⟩
    linarith [hpos π]
  · let P_c : ℕ → Unit → PMF ℕ := fun x _ ↦
      if x = 0 then PMF.pure 0 else natHalfLadderRelPMF (x - 1)
    let ρ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else 1
    let U_forb : Set ℕ := ∅; let E : Set ℕ := {0}; let H := (U_forb ∪ E)ᶜ
    have hUE : Disjoint U_forb E := by simp [U_forb]
    have hH : ∀ x : ℕ, x ∈ H ↔ x ≠ 0 := by simp [H, U_forb, E]
    have hρ_nn : ∀ u x, 0 ≤ ρ u x := fun _ x ↦ by dsimp only [ρ]; split_ifs <;> norm_num
    have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C :=
      ⟨1, fun _ x ↦ by dsimp only [ρ]; split_ifs <;> norm_num⟩
    have hρUE : ∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0 := fun _ x hx ↦ by
      have hx0 : x = 0 := by simpa [U_forb, E] using hx
      subst hx0; simp [ρ]
    have hπ1_all : ∀ (π : Policy ℕ Unit) (x : ℕ), π x () = 1 :=
      fun π x ↦ by simpa [tsum_fintype] using (π x).tsum_coe
    have hP0 : ∀ π : Policy ℕ Unit, inducedTransition P_c π 0 = PMF.pure 0 := fun π ↦ by
      ext y; rw [inducedTransition_apply, PMF.bind_apply]; simp [P_c, tsum_fintype, hπ1_all π 0]
    have hPn : ∀ (π : Policy ℕ Unit) (n : ℕ),
        inducedTransition P_c π (n + 1) = natHalfLadderRelPMF n := fun π n ↦ by
      ext y; rw [inducedTransition_apply, PMF.bind_apply]
      simp [P_c, tsum_fintype, hπ1_all π (n + 1)]
    have hTab : ∀ (π : Policy ℕ Unit) (t a : ℕ) (j : ↥H),
        tabooKernelPow (inducedTransition P_c π) H t
            ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ j =
          if j.1 = a + 1 + t then (1 / 2 : ℝ) ^ t else 0 := fun π ↦
      natHalfLadderRel_tabooKernelPow (inducedTransition P_c π) hH (hPn π)
    have hprob_lt : ∀ (π : Policy ℕ Unit) (a t : ℕ),
        (chainPointLaw (inducedTransition P_c π) (a + 1)).real
          {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = (1 / 2 : ℝ) ^ t := fun π a t ↦ by
      let S : ↥H → Set (ℕ → ℕ) :=
        fun j ↦ {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w ∧ w t = j.1}
      have hdisj : Pairwise (Disjoint on S) := fun _ _ hab ↦
        Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
      have hmeas : ∀ j : ↥H, MeasurableSet (S j) := fun j ↦
        ((pathFiltration ℕ).le t _
          ((isStoppingTime_firstHitTime (U_forb ∪ E)).measurableSet_gt t)).inter
          ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
      have hun : {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = ⋃ j : ↥H, S j := by
        ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun h ↦ ⟨⟨w t, lt_firstHitTime_iff.1 h t le_rfl⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      have hne : ∑' j : ↥H, chainPointLaw (inducedTransition P_c π) (a + 1) (S j) ≠ ⊤ := by
        rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
      have hhas := ennreal_hasSum_toReal_rs hne
      have hterm : ∀ j : ↥H, (chainPointLaw (inducedTransition P_c π) (a + 1) (S j)).toReal =
          tabooKernelPow (inducedTransition P_c π) H t
            ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ j := fun j ↦ by
        rw [tabooKernelPow_def, measureReal_def]; congr 2; ext w
        simp only [S, Set.mem_ofPred_eq, lt_firstHitTime_iff, H, Set.mem_compl_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
        exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
      simp_rw [hterm] at hhas
      rw [measureReal_def, hun, measure_iUnion hdisj hmeas, ← hhas.tsum_eq]
      simp_rw [hTab π t a]
      rw [tsum_eq_single ⟨a + 1 + t, (hH _).2 (by omega)⟩ fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Subtype.ext h))]
      simp
    have hTrans : ∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition P_c π) H ∧
        ∀ i : ↥H, Summable (mdpGreenKernel P_c H π i) := fun π ↦ by
      have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
          (chainPointLaw (inducedTransition P_c π) i.1).real
            {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun i ↦ by
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ((hH i.1).1 i.2)
        have heq : (fun t : ℕ ↦ (chainPointLaw (inducedTransition P_c π) i.1).real
            {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w}) = fun t ↦ (1 / 2 : ℝ) ^ t :=
          funext fun t ↦ by rw [ha, hprob_lt π a t]
        rw [heq]; exact summable_geometric_two
      have hTT : IsTabooTransientOn (inducedTransition P_c π) H := by
        rw [isTabooTransientOn_iff]; intro x hx
        have hlim : Tendsto (fun t : ℕ ↦ (chainPointLaw (inducedTransition P_c π) x).real
            {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w}) atTop (𝓝 0) :=
          (hsum_lt ⟨x, hx⟩).tendsto_atTop_zero
        have h0 : (chainPointLaw (inducedTransition P_c π) x).real {w | ∀ s : ℕ, w s ∈ H} = 0 :=
          le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun t ↦
            measureReal_mono fun w hw ↦ lt_firstHitTime_iff.2 fun s _ ↦ hw s)) measureReal_nonneg
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
      refine ⟨?_, fun i ↦ (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime
        P_c π hTT i).2 (hsum_lt i)⟩
      rw [isTransientOn_iff]; intro x _
      let P := inducedTransition P_c π
      have hzero_stay : chainPointLaw P x {w : ℕ → ℕ | ∀ t : ℕ, w t ∈ H} = 0 := by
        by_cases hx : x ∈ H
        · exact (isTabooTransientOn_iff _ _).1 hTT x hx
        · have hae0 : ∀ᵐ w ∂chainPointLaw P x, w 0 = x := by
            rw [chainPointLaw_def, chainLaw_def]
            exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) x
          exact measure_mono_null (t := {w : ℕ → ℕ | w 0 ≠ x})
            (fun w hw h0 ↦ hx (h0 ▸ hw 0)) (ae_iff.1 hae0)
      have hsub : {w : ℕ → ℕ | ∃ᶠ t in atTop, w t ∈ H} ⊆
          {w | ∀ t : ℕ, w t ∈ H} ∪
            ⋃ k : ℕ, ⋃ j : ↥H, {w | w k ∉ H} ∩ {w | w (k + 1) = j.1} := by
        intro w hw
        by_cases hall : ∀ t : ℕ, w t ∈ H
        · exact Or.inl hall
        · push Not at hall; obtain ⟨t₀, ht₀⟩ := hall
          by_cases hre : ∃ k : ℕ, w k ∉ H ∧ w (k + 1) ∈ H
          · obtain ⟨k, hk, hks⟩ := hre
            exact Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨⟨w (k + 1), hks⟩, hk, rfl⟩⟩)
          · push Not at hre
            have hstay : ∀ m : ℕ, w (t₀ + m) ∉ H :=
              fun m ↦ Nat.rec (by simpa using ht₀) (fun m ih ↦ hre (t₀ + m) ih) m
            obtain ⟨t, ht0, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw t₀
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht0
            exact False.elim (hstay m htH)
      refine measure_mono_null hsub (measure_union_null hzero_stay
        (measure_iUnion_null fun k ↦ measure_iUnion_null fun j ↦ ?_))
      have hkH : MeasurableSet[pathFiltration ℕ k] {w : ℕ → ℕ | w k ∉ H} :=
        (adapted_coord ℕ k) (DiscreteMeasurableSpace.forall_measurableSet Hᶜ)
      rw [chainPointLaw_def, chainLaw_inter_eval_succ (Measure.dirac x) P hkH j.1]
      refine tsum_eq_zero_iff.2 fun y ↦ ?_
      by_cases hy : y ∈ H
      · have hemp : {w : ℕ → ℕ | w k ∉ H} ∩ {w | w k = y} = ∅ := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 h2; exact h1 (h2 ▸ hy)
        rw [hemp, measure_empty, zero_mul]
      · have hy0 : y = 0 := by by_contra hyne; exact hy ((hH y).2 hyne)
        have hj0 : j.1 ≠ 0 := (hH j.1).1 j.2
        rw [hy0]; dsimp only [P]; rw [hP0 π, PMF.pure_apply]; simp [hj0]
    have hrel_univ : relativelySafePolicies P_c U_forb E 1 = Set.univ := by
      ext π; simp only [Set.mem_univ, iff_true, mem_relativelySafePolicies_iff,
        isRelativelySafe_iff_forall]
      intro i
      have hK0 : forbiddenStepVec P_c U_forb H π i = 0 := by
        rw [forbiddenStepVec_apply]; refine (tsum_congr fun _ ↦ ?_).trans tsum_zero; simp [U_forb]
      rw [hK0, one_mul]; exact targetStepVec_nonneg P_c E H π i
    have hne_rel : Nonempty ↥(relativelySafePolicies P_c U_forb E 1) := by
      rw [hrel_univ]; exact ⟨⟨purePolicy (fun _ ↦ ()), Set.mem_univ _⟩⟩
    have hR_all : ∀ (π : Policy ℕ Unit) (b : ℕ),
        stageCostKernel ρ H π ⟨b + 1, (hH (b + 1)).2 (Nat.succ_ne_zero b)⟩ = 1 := fun π b ↦ by
      have hπb : (π (b + 1) ()).toReal = 1 := by simp [hπ1_all π (b + 1)]
      rw [stageCostKernel_apply, tsum_fintype]; simp [hπb, ρ]
    have hG : ∀ (π : Policy ℕ Unit) (a b : ℕ),
        mdpGreenKernel P_c H π ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩
            ⟨b + 1, (hH (b + 1)).2 (Nat.succ_ne_zero b)⟩ =
          if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0 := fun π a b ↦ by
      rw [mdpGreenKernel_def, greenKernel_def]
      simp_rw [hTab π _ a ⟨b + 1, (hH (b + 1)).2 (Nat.succ_ne_zero b)⟩]
      by_cases hab : a ≤ b
      · rw [ite_eq_left hab, tsum_eq_single (b - a) fun t ht ↦ ?_]
        · simp [show b + 1 = a + 1 + (b - a) by omega]
        · simp [show b + 1 ≠ a + 1 + t by omega]
      · rw [ite_eq_right hab]; refine (tsum_congr fun t ↦ ?_).trans tsum_zero
        simp [show b + 1 ≠ a + 1 + t by omega]
    have hcost_val : ∀ (π : Policy ℕ Unit) (j : ↥H),
        reachAvoidCost P_c ρ U_forb E π j.1 = 2 := fun π j ↦ by
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ((hH j.1).1 j.2)
      have hj : j = ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ := Subtype.ext ha
      subst hj
      have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
          (chainPointLaw (inducedTransition P_c π) i.1).real
            {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun i ↦
        (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime P_c π
          (hTrans π).1.isTabooTransientOn i).1 ((hTrans π).2 i)
      rw [reachAvoidCost_def,
        stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hρ_bd hρUE π hsum_lt]
      let e : ℕ ≃ ↥H := ⟨fun b ↦ ⟨b + 1, (hH (b + 1)).2 (Nat.succ_ne_zero b)⟩, fun y ↦ y.1 - 1,
        fun b ↦ by simp, fun ⟨y, hy⟩ ↦ Subtype.ext (by
          have hy0 : y ≠ 0 := (hH y).1 hy; dsimp only; omega)⟩
      rw [← e.tsum_eq (fun m ↦ mdpGreenKernel P_c H π
        ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ m * stageCostKernel ρ H π m)]
      have hterm : ∀ b : ℕ, mdpGreenKernel P_c H π
            ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ (e b) *
          stageCostKernel ρ H π (e b) = if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0 := fun b ↦ by
        rw [show e b = ⟨b + 1, (hH (b + 1)).2 (Nat.succ_ne_zero b)⟩ from rfl,
          hG π a b, hR_all π b, mul_one]
      rw [tsum_congr hterm]
      let g : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
      have hshift : (fun b : ℕ ↦ if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0) =
          Function.extend (fun k : ℕ ↦ a + k) g 0 := by
        ext b; by_cases hab : a ≤ b
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
          rw [ite_eq_left hab, (add_right_injective a).extend_apply g 0 k]; simp [g]
        · have hnotin : b ∉ Set.range (fun k : ℕ ↦ a + k) := by
            rintro ⟨k, rfl⟩; exact hab (Nat.le_add_right a k)
          rw [ite_eq_right hab, Function.extend_apply' _ _ _ hnotin]; rfl
      rw [hshift, tsum_extend_zero (add_right_injective a)]; exact tsum_geometric_two
    have hopt : ∀ j : ↥H, relSafeOptimalValue P_c ρ U_forb E 1 j.1 = 2 := fun j ↦ by
      rw [relSafeOptimalValue_def]; simp_rw [hcost_val _ j]; exact ciInf_const
    refine ⟨P_c, ρ, hUE, hρ_nn, hρUE, hTrans, hrel_univ, hopt, fun C hC0 ↦ ?_⟩
    let V : ↥H → ℝ := fun j ↦ 2 + C * (2 : ℝ) ^ (j.1 - 1)
    have hBell_eval : ∀ (π : Policy ℕ Unit) (j : ↥H),
        stageCostKernel ρ H π j + ∑' m : ↥H, mdpTabooMatrix P_c H π j m * V m =
          V j := fun π j ↦ by
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ((hH j.1).1 j.2)
      have hj : j = ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ := Subtype.ext ha
      subst hj
      have hQ : (∑' m : ↥H,
            mdpTabooMatrix P_c H π ⟨a + 1, (hH (a + 1)).2 (Nat.succ_ne_zero a)⟩ m * V m) =
          (1 / 2 : ℝ) * V ⟨a + 2, (hH (a + 2)).2 (Nat.succ_ne_zero _)⟩ := by
        rw [tsum_eq_single ⟨a + 2, (hH (a + 2)).2 (Nat.succ_ne_zero _)⟩ fun m hm ↦ ?_]
        · rw [mdpTabooMatrix_apply, hPn π a, natHalfLadderRelPMF_succ,
            ENNReal.toReal_ofReal (by norm_num)]
        · have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
          rw [mdpTabooMatrix_apply, hPn π a, natHalfLadderRelPMF_eq_zero hma ((hH m.1).1 m.2),
            ENNReal.toReal_zero, zero_mul]
      rw [hR_all π a, hQ]; dsimp only [V]
      simp only [Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega, pow_succ']; ring
    refine ⟨fun j ↦ ((iInf_congr fun π : ↥(relativelySafePolicies P_c U_forb E 1) ↦
        hBell_eval π.1 j).trans ciInf_const).symm,
      fun π _ j ↦ by linarith [hBell_eval π j], fun hCpos j ↦ ?_⟩
    rw [hopt j]; dsimp only [V]
    linarith [mul_pos hCpos (pow_pos (by norm_num : (0 : ℝ) < 2) (j.1 - 1))]

end RelSafeDP

end Papers.arxiv_2109_03307
