module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07643.ClosureDecompositions

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ad-Hoc Non-Chordal Closure Consistency and Bias Counterexamples

Formalization of Section `\ref{sec:motifdecomp}` (part 2, lines 1107–1200) of Bert Wuyts and Jan
Sieber, *"Mean-field models of dynamics on networks via moment closure: an automated procedure"*
(`arXiv:2111.07643`): MF1 consistency exponent `consistencyExponent`, its uniqueness and vanishing
on tree decompositions, literal `\eqref{eq:dec:mot:nchord}` / `\eqref{eq:dec:nchord}` errata
witnesses on `K₃` and `K_{1,3}`, and the non-distance-hereditary (`latSixGraph`) and Markov
separation (`cycleGraph 4`) bias counterexamples of paragraph `\ref{pt:exactness}`.

## Main declarations

* `Papers.arxiv_2111_07643.consistencyExponent`, `adHocClosure_eq_mf1_of_product`,
  `consistencyExponent_unique`, `consistencyExponent_eq_zero_of_isTreeDecomposition`
* `Papers.arxiv_2111_07643.literal_allPairs_k3_discrepancy`, `starThreeGraph`,
  `starThreeMarkovDist`, `isGlobalMarkov_starThreeMarkovDist`,
  `literal_orderedPairs_k13_discrepancy`
* `Papers.arxiv_2111_07643.latSixGraph`, `latSixSubgraph_iso_pathFive`,
  `latSixGraph_induce_not_distHereditary`, `cycleFourSubgraph_iso_pathThree`,
  `cycleFourSubgraph_distHereditary`, `not_cycleFour_separates_0_2_by_1`,
  `cycleFour_separates_0_2_by_1_3`, `not_configCondIndep_c4RingDist_0_2_given_1`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:motifdecomp}` (`\eqref{eq:dec:nchord}`, `\eqref{eq:dec:mot:nchord}`,
    consistency exponent `γ_p`, and `\ref{pt:exactness}`): all theorems above.

## Formalization Notes

- Compiled `\eqref{eq:dec:mot:nchord}` (line 1148) writes `\prod_{j, k}` without `j ≠ k` or
  `j < k`, squaring all denominators and inserting self-overlaps
  (`literal_allPairs_k3_discrepancy`), and `\eqref{eq:dec:nchord}` / `\eqref{eq:dec:moti:nchord}`
  (lines 1050, 1114) sum over ordered pairs `k ≠ j` rather than unordered links
  (`literal_orderedPairs_k13_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open ProbabilityTheory

/-! ### 1. Ad-Hoc Non-Chordal Closure and MF1 Consistency -/

section AdHocNonChordalClosure

/-- Consistency exponent `γ_p = 1 + ∑ e, 1_{p ∈ L e} - ∑ i, 1_{p ∈ J i}` ensuring reduction of
ad-hoc non-chordal closures to MF1 products. -/
def consistencyExponent {I E : Type*} [Fintype I] [Fintype E] {m : ℕ}
    (J : I → Finset (Fin m)) (L : E → Finset (Fin m)) (p : Fin m) : ℤ :=
  1 + (∑ e : E, if p ∈ L e then (1 : ℤ) else 0) - ∑ i : I, if p ∈ J i then (1 : ℤ) else 0
theorem consistencyExponent_def {I E : Type*} [Fintype I] [Fintype E] {m : ℕ}
    (J : I → Finset (Fin m)) (L : E → Finset (Fin m)) (p : Fin m) :
    consistencyExponent J L p =
      1 + (∑ e : E, if p ∈ L e then (1 : ℤ) else 0) - ∑ i : I, if p ∈ J i then (1 : ℤ) else 0 := rfl
theorem consistencyExponent_eq_card {I E : Type*} [Fintype I] [Fintype E] {m : ℕ}
    (J : I → Finset (Fin m)) (L : E → Finset (Fin m)) (p : Fin m) :
    consistencyExponent J L p = 1 + ((Finset.univ.filter fun e : E ↦ p ∈ L e).card : ℤ) -
      ((Finset.univ.filter fun i : I ↦ p ∈ J i).card : ℤ) := by
  rw [consistencyExponent_def, Finset.card_filter, Finset.card_filter]; push_cast; rfl

private lemma prod_prod_mem_eq_prod_zpow {K : Type*} [Fintype K] {m : ℕ}
    (F : K → Finset (Fin m)) (u : Fin m → ℝ) :
    (∏ k : K, ∏ p ∈ F k, u p) = ∏ p : Fin m, (u p) ^ (∑ k : K, if p ∈ F k then (1 : ℤ) else 0) := by
  have hr : ∀ k : K, (∏ p ∈ F k, u p) = ∏ p : Fin m, if p ∈ F k then u p else 1 := fun k ↦ by
    rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext p; simp) fun _ _ ↦ rfl
  simp_rw [hr]; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp : (∏ k : K, if p ∈ F k then u p else 1) =
      ∏ k : K, (u p) ^ (if p ∈ F k then (1 : ℕ) else 0) :=
    Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hp, Finset.prod_pow_eq_pow_sum, ← zpow_natCast]
  congr 1; push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp

/-- **Exact MF1 consistency of ad-hoc closure**: under product law `f S = ∏ p ∈ S, u p` with
`u p ≠ 0`, `(∏ i, f (J i)) / (∏ e, f (L e)) * ∏ p, (u p) ^ (consistencyExponent J L p) = ∏ p, u p`.
-/
theorem adHocClosure_eq_mf1_of_product {I E : Type*} [Fintype I] [Fintype E] {m : ℕ}
    (J : I → Finset (Fin m)) (L : E → Finset (Fin m)) (u : Fin m → ℝ) (hu : ∀ p, u p ≠ 0) :
    ((∏ i : I, ∏ p ∈ J i, u p) / (∏ e : E, ∏ p ∈ L e, u p)) *
        (∏ p : Fin m, (u p) ^ (consistencyExponent J L p)) = ∏ p : Fin m, u p := by
  rw [prod_prod_mem_eq_prod_zpow J u, prod_prod_mem_eq_prod_zpow L u,
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← zpow_sub₀ (hu p), ← zpow_add₀ (hu p), consistencyExponent_def,
    show ((∑ i : I, if p ∈ J i then (1 : ℤ) else 0) -
        (∑ e : E, if p ∈ L e then (1 : ℤ) else 0)) +
      (1 + (∑ e : E, if p ∈ L e then (1 : ℤ) else 0) -
        ∑ i : I, if p ∈ J i then (1 : ℤ) else 0) = 1 by ring, zpow_one]

/-- Uniqueness of `consistencyExponent`: if `γ` reduces the ad-hoc formula to `∏ p, u p` for
every nonvanishing `u`, then `γ = consistencyExponent J L`. -/
theorem consistencyExponent_unique {I E : Type*} [Fintype I] [Fintype E] {m : ℕ}
    (J : I → Finset (Fin m)) (L : E → Finset (Fin m)) (γ : Fin m → ℤ)
    (hmatch : ∀ u : Fin m → ℝ, (∀ p, u p ≠ 0) →
      ((∏ i : I, ∏ p ∈ J i, u p) / (∏ e : E, ∏ p ∈ L e, u p)) *
        (∏ p : Fin m, (u p) ^ (γ p)) = ∏ p : Fin m, u p) :
    γ = consistencyExponent J L := by
  funext p₀; let u : Fin m → ℝ := Function.update (fun _ ↦ 1) p₀ 2
  have hu : ∀ p : Fin m, u p ≠ 0 := fun p ↦ by by_cases hp : p = p₀ <;> simp [u, hp]
  have hratio : (∏ i : I, ∏ p ∈ J i, u p) / (∏ e : E, ∏ p ∈ L e, u p) ≠ 0 := div_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun p _ ↦ hu p)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun p _ ↦ hu p)
  have hpow := mul_left_cancel₀ hratio
    ((hmatch u hu).trans (adHocClosure_eq_mf1_of_product J L u hu).symm)
  have heval : ∀ e : Fin m → ℤ, (∏ p : Fin m, (u p) ^ (e p)) = (2 : ℝ) ^ (e p₀) := fun e ↦ by
    rw [Finset.prod_eq_single p₀]
    · simp [u]
    · intro p _ hp; simp [u, hp]
    · simp
  rw [heval γ, heval (consistencyExponent J L)] at hpow; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hpow ((zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt).ne)
  · exact absurd hpow ((zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt).ne')

/-- **Vanishing of `consistencyExponent` on any tree decomposition**: for every `p : Fin m`,
`consistencyExponent bag (fun e : T.edgeFinset ↦ edgeBagFinsetSep bag e.1) p = 0`. -/
theorem consistencyExponent_eq_zero_of_isTreeDecomposition {I : Type*} [Fintype I]
    {m : ℕ} {G : SimpleGraph (Fin m)} {T : SimpleGraph I} [Fintype T.edgeSet]
    (bag : I → Finset (Fin m))
    (hTD : G.IsTreeDecomposition T (fun i ↦ (bag i : Set (Fin m)))) (p : Fin m) :
    consistencyExponent bag (fun e : T.edgeFinset ↦ edgeBagFinsetSep bag e.1) p = 0 := by
  classical
  let F : Set I := {i : I | p ∈ (bag i : Set (Fin m))}
  have hcard := (⟨hTD.connected_fiber p, hTD.isTree.isAcyclic.induce F⟩ : (T.induce F).IsTree)
    |>.card_edgeFinset
  have hV : Fintype.card F = (Finset.univ.filter fun i : I ↦ p ∈ bag i).card := by
    rw [Fintype.card_subtype]; rfl
  have hE : (T.induce F).edgeFinset.card =
      (Finset.univ.filter fun e : T.edgeFinset ↦ p ∈ edgeBagFinsetSep bag e.1).card := by
    refine Finset.card_bij
      (fun e he ↦ ⟨Sym2.map Subtype.val e, SimpleGraph.mem_edgeFinset.mpr ?_⟩) ?_ ?_ ?_
    · induction e using Sym2.ind with | _ a b =>
      exact T.mem_edgeSet.mpr (SimpleGraph.mem_edgeFinset.mp he : (T.induce F).Adj a b)
    · intro e _; induction e using Sym2.ind with | _ a b =>
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change p ∈ edgeBagFinsetSep bag s(a.1, b.1)
      rw [edgeBagFinsetSep_mk, Finset.mem_inter]; exact ⟨a.2, b.2⟩
    · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.coe_injective (congrArg Subtype.val heq)
    · intro ⟨e, heT⟩ heF; have hp := (Finset.mem_filter.mp heF).2
      induction e using Sym2.ind with | _ a b =>
      rw [edgeBagFinsetSep_mk, Finset.mem_inter] at hp
      exact ⟨s(⟨a, hp.1⟩, ⟨b, hp.2⟩),
        SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heT)), rfl⟩
  rw [consistencyExponent_eq_card, ← hV, ← hE]; omega

private lemma unif3_cm (S : Finset (Fin 3)) (k : ℕ)
    (hk : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      if ((0 : Fin 3) ∈ S → a = 0) ∧ ((1 : Fin 3) ∈ S → b = 0) ∧
          ((2 : Fin 3) ∈ S → c = 0) then (1 : ℕ) else 0) = k) :
    cylinderMarginal (fun _ : Fin 3 → Fin 2 ↦ (1 / 8 : ℝ)) (S : Set (Fin 3)) (fun _ ↦ 0) =
      (k : ℝ) / 8 := by
  rw [← hk]; classical
  let eq3 : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2,
      fun x ↦ (x 0, x 1, x 2), fun ⟨_, _, _⟩ ↦ rfl, fun x ↦ by funext i; fin_cases i <;> rfl⟩
  rw [cylinderMarginal_eq_sum, ← eq3.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, apply_ite (· / (8 : ℝ)), zero_div]
  have heq : (∀ v ∈ (S : Set (Fin 3)), eq3 (a, b, c) v = (fun _ ↦ (0 : Fin 2)) v) ↔
      ((0 : Fin 3) ∈ S → a = 0) ∧ ((1 : Fin 3) ∈ S → b = 0) ∧ ((2 : Fin 3) ∈ S → c = 0) := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [eq3]
  exact ite_congr (propext heq) (fun _ ↦ by norm_num) (fun _ ↦ rfl)

/-- **Erratum witness for literal `\prod_{j, k}` (`\eqref{eq:dec:mot:nchord}`, line 1148)** on
`K₃`: including `j = k` cancels the numerator (`64 ≠ 1/8`) on the uniform law `fun _ ↦ 1/8`. -/
theorem literal_allPairs_k3_discrepancy :
    let J : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let P : (Fin 3 → Fin 2) → ℝ := fun _ ↦ 1 / 8
    let x : Fin 3 → Fin 2 := fun _ ↦ 0
    let pS := fun S : Finset (Fin 3) ↦ cylinderMarginal P (S : Set (Fin 3)) x
    IsProbDist P ∧ ((∏ j : Fin 3, pS (J j)) / (pS {0} * pS {1} * pS {2}) = P x) ∧
      ((∏ j : Fin 3, pS (J j)) / (∏ j : Fin 3, ∏ k : Fin 3, pS (J j ∩ J k)) = 64) := by
  have h01 := unif3_cm {0, 1} 2 (by decide); have h12 := unif3_cm {1, 2} 2 (by decide)
  have h02 := unif3_cm {0, 2} 2 (by decide); have h0 := unif3_cm {0} 4 (by decide)
  have h1 := unif3_cm {1} 4 (by decide); have h2 := unif3_cm {2} 4 (by decide)
  have hJ : ∀ j, (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) j =
      match j with | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2} := fun j ↦ by fin_cases j <;> rfl
  refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩, ?_, ?_⟩
  · dsimp only; rw [Fin.prod_univ_three, hJ 0, hJ 1, hJ 2, h01, h12, h02, h0, h1, h2]; norm_num
  · dsimp only; rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
      Fin.prod_univ_three, Fin.prod_univ_three, hJ 0, hJ 1, hJ 2, Finset.inter_self,
      Finset.inter_self, Finset.inter_self,
      show ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = {1} from by decide,
      show ({1, 2} : Finset (Fin 3)) ∩ {0, 1} = {1} from by decide,
      show ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} from by decide,
      show ({0, 2} : Finset (Fin 3)) ∩ {0, 1} = {0} from by decide,
      show ({1, 2} : Finset (Fin 3)) ∩ {0, 2} = {2} from by decide,
      show ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} from by decide,
      h01, h12, h02, h0, h1, h2]; norm_num

/-- **3-star graph `K_{1,3}` on `Fin 4`** with hub `1` connected to leaves `0, 2, 3`. -/
def starThreeGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, hne⟩ ↦ hne h1) (fun ⟨h1, hne⟩ ↦ hne h1)⟩
theorem starThreeGraph_def (u v : Fin 4) :
    starThreeGraph.Adj u v = ((u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1)) := rfl
@[simp, grind =] theorem starThreeGraph_adj {u v : Fin 4} :
    starThreeGraph.Adj u v ↔ (u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1) := Iff.rfl
instance instDecidableRelStarThreeGraphAdj : DecidableRel starThreeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 1 ∧ v ≠ 1) ∨ (v = 1 ∧ u ≠ 1)))

private def finFourEquiv (α : Type*) : (α × α × α × α) ≃ (Fin 4 → α) :=
  ⟨fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2,
    fun x ↦ (x 0, x 1, x 2, x 3), fun ⟨_, _, _, _⟩ ↦ rfl,
    fun x ↦ by funext i; fin_cases i <;> rfl⟩

private lemma sum_fin_four {α : Type*} [Fintype α] (f : (Fin 4 → α) → ℝ) :
    (∑ x : Fin 4 → α, f x) =
      ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f (finFourEquiv α (a, b, c, d)) :=
  ((finFourEquiv α).sum_comp f).symm.trans <| (Fintype.sum_prod_type _).trans <|
    Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_prod_type _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma cm_fin_four_nat {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin 4 → α) → ℝ) (w : α → α → α → α → ℕ) (Z : ℝ)
    (hp : ∀ a b c d, p (finFourEquiv α (a, b, c, d)) = (w a b c d : ℝ) / Z)
    (S : Finset (Fin 4)) (x₀ : α) :
    cylinderMarginal p (S : Set (Fin 4)) (fun _ ↦ x₀) =
      ((∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
        if ((0 : Fin 4) ∈ S → a = x₀) ∧ ((1 : Fin 4) ∈ S → b = x₀) ∧
            ((2 : Fin 4) ∈ S → c = x₀) ∧ ((3 : Fin 4) ∈ S → d = x₀) then
          w a b c d else 0 : ℕ) : ℝ) / Z := by
  classical
  rw [cylinderMarginal_eq_sum, sum_fin_four]; simp_rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Nat.cast_ite, Nat.cast_zero, apply_ite (· / Z), zero_div]
  have heq : (∀ v ∈ (S : Set (Fin 4)), finFourEquiv α (a, b, c, d) v = (fun _ ↦ x₀) v) ↔
      ((0 : Fin 4) ∈ S → a = x₀) ∧ ((1 : Fin 4) ∈ S → b = x₀) ∧
        ((2 : Fin 4) ∈ S → c = x₀) ∧ ((3 : Fin 4) ∈ S → d = x₀) := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp [finFourEquiv]
  exact ite_congr (propext heq) (fun _ ↦ hp a b c d) (fun _ ↦ rfl)

/-- Strictly positive global Markov distribution on `starThreeGraph` (`K_{1,3}`, `Z = 54`). -/
noncomputable def starThreeMarkovDist (x : Fin 4 → Fin 2) : ℝ :=
  ((if x 0 = x 1 then (2 : ℝ) else 1) * (if x 1 = x 2 then 2 else 1) *
    (if x 1 = x 3 then 2 else 1)) / 54
@[simp, grind =] theorem starThreeMarkovDist_apply (x : Fin 4 → Fin 2) :
    starThreeMarkovDist x = ((if x 0 = x 1 then (2 : ℝ) else 1) *
      (if x 1 = x 2 then 2 else 1) * (if x 1 = x 3 then 2 else 1)) / 54 := rfl

theorem starThreeMarkovDist_pos (x : Fin 4 → Fin 2) : 0 < starThreeMarkovDist x := by
  rw [starThreeMarkovDist_apply]; positivity

theorem isProbDist_starThreeMarkovDist : IsProbDist starThreeMarkovDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ (starThreeMarkovDist_pos x).le, ?_⟩
  rw [sum_fin_four]; simp only [Fin.sum_univ_two, starThreeMarkovDist_apply, finFourEquiv]; norm_num

theorem isGlobalMarkov_starThreeMarkovDist :
    IsGlobalMarkov starThreeGraph (configCondIndep isProbDist_starThreeMarkovDist) :=
  (HasPosCliqueFactorization.of_prod_cliques (G := starThreeGraph) (p := starThreeMarkovDist)
    (ι := Fin 3) (fun | 0 => {0, 1} | 1 => {1, 2} | 2 => {1, 3})
    (fun | 0 => fun x ↦ (if x 0 = x 1 then (2 : ℝ) else 1) / 54
         | 1 => fun x ↦ if x 1 = x 2 then (2 : ℝ) else 1
         | 2 => fun x ↦ if x 1 = x 3 then (2 : ℝ) else 1)
    (fun i x ↦ by fin_cases i <;> positivity)
    (fun i x y hxy ↦ by
      fin_cases i <;> [simp [hxy 0 (by simp), hxy 1 (by simp)];
        simp [hxy 1 (by simp), hxy 2 (by simp)]; simp [hxy 1 (by simp), hxy 3 (by simp)]])
    (fun i a ha b hb hne ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all)
    fun x ↦ by rw [Fin.prod_univ_three, starThreeMarkovDist_apply]; ring).isGlobalMarkov
      isProbDist_starThreeMarkovDist

private lemma star3_cm_zero (S : Finset (Fin 4)) (k : ℕ)
    (hk : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      if ((0 : Fin 4) ∈ S → a = 0) ∧ ((1 : Fin 4) ∈ S → b = 0) ∧
          ((2 : Fin 4) ∈ S → c = 0) ∧ ((3 : Fin 4) ∈ S → d = 0) then
        (if a = b then 2 else 1) * (if b = c then 2 else 1) *
          (if b = d then 2 else 1) else 0) = k) :
    cylinderMarginal starThreeMarkovDist (S : Set (Fin 4)) (fun _ ↦ 0) = (k : ℝ) / 54 := by
  have hc (p : Prop) [Decidable p] :
      ((if p then (2 : ℕ) else 1 : ℕ) : ℝ) = if p then (2 : ℝ) else 1 := by split_ifs <;> norm_num
  rw [← hk]; exact cm_fin_four_nat starThreeMarkovDist _ 54 (fun a b c d ↦ by
    rw [starThreeMarkovDist_apply]; simp only [finFourEquiv, Equiv.coe_fn_mk, Nat.cast_mul, hc]
    rfl) S 0

/-- **Erratum witness for ordered `\prod_{j, k ≠ j}` (`\eqref{eq:dec:nchord}`,
`\eqref{eq:dec:moti:nchord}`) on `K_{1,3}`**: unordered `\eqref{eq:clstar2}` gives `4/27`, while
ordered `j ≠ k` squares the denominator. -/
theorem literal_orderedPairs_k13_discrepancy :
    let J : Fin 3 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {1, 2, 3}]
    let x : Fin 4 → Fin 2 := fun _ ↦ 0
    let pS := fun S : Finset (Fin 4) ↦ cylinderMarginal starThreeMarkovDist (S : Set (Fin 4)) x
    let ordDen : ℝ := ∏ j : Fin 3, ∏ k ∈ Finset.univ.erase j, pS (J j ∩ J k)
    (pS {0, 1} ≠ pS {0} * pS {1}) ∧ ((∏ j : Fin 3, pS (J j)) * pS {1} /
        (pS {0, 1} * pS {1, 2} * pS {1, 3}) = starThreeMarkovDist x) ∧
      ((∏ j : Fin 3, pS (J j)) / ordDen * pS {1} = 4) ∧
      ((∏ j : Fin 3, pS (J j)) / ordDen * (pS {0} * pS {1} ^ 4 * pS {2} * pS {3}) = 1 / 16) ∧
      (starThreeMarkovDist x = 4 / 27) := by
  have h1 : ∀ i : Fin 4, cylinderMarginal starThreeMarkovDist
      (({i} : Finset (Fin 4)) : Set (Fin 4)) (fun _ ↦ 0) = 1 / 2 := fun i ↦ by
    fin_cases i <;> rw [star3_cm_zero _ 27 (by decide)] <;> norm_num
  have hp01 : cylinderMarginal starThreeMarkovDist (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
      (fun _ ↦ 0) = 1 / 3 := by rw [star3_cm_zero _ 18 (by decide)]; norm_num
  have hp12 : cylinderMarginal starThreeMarkovDist (({1, 2} : Finset (Fin 4)) : Set (Fin 4))
      (fun _ ↦ 0) = 1 / 3 := by rw [star3_cm_zero _ 18 (by decide)]; norm_num
  have hp13 : cylinderMarginal starThreeMarkovDist (({1, 3} : Finset (Fin 4)) : Set (Fin 4))
      (fun _ ↦ 0) = 1 / 3 := by rw [star3_cm_zero _ 18 (by decide)]; norm_num
  have hp012 : cylinderMarginal starThreeMarkovDist (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
      (fun _ ↦ 0) = 2 / 9 := by rw [star3_cm_zero _ 12 (by decide)]; norm_num
  have hp013 : cylinderMarginal starThreeMarkovDist (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4))
      (fun _ ↦ 0) = 2 / 9 := by rw [star3_cm_zero _ 12 (by decide)]; norm_num
  have hp123 : cylinderMarginal starThreeMarkovDist (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))
      (fun _ ↦ 0) = 2 / 9 := by rw [star3_cm_zero _ 12 (by decide)]; norm_num
  have hx : starThreeMarkovDist (fun _ ↦ 0) = 4 / 27 := by rw [starThreeMarkovDist_apply]; norm_num
  have hJ : ∀ j, (![{0, 1, 2}, {0, 1, 3}, {1, 2, 3}] : Fin 3 → Finset (Fin 4)) j =
      match j with | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {1, 2, 3} := fun j ↦ by
    fin_cases j <;> rfl
  have hnum : (∏ j : Fin 3, cylinderMarginal starThreeMarkovDist
      ((![{0, 1, 2}, {0, 1, 3}, {1, 2, 3}] : Fin 3 → Finset (Fin 4)) j : Set (Fin 4))
        (fun _ ↦ 0)) = (2 / 9 : ℝ) ^ 3 := by
    rw [Fin.prod_univ_three, hJ 0, hJ 1, hJ 2, hp012, hp013, hp123]; ring
  have hord : (∏ j : Fin 3, ∏ k ∈ Finset.univ.erase j, cylinderMarginal starThreeMarkovDist
      ((((![{0, 1, 2}, {0, 1, 3}, {1, 2, 3}] : Fin 3 → Finset (Fin 4)) j ∩
        (![{0, 1, 2}, {0, 1, 3}, {1, 2, 3}] : Fin 3 → Finset (Fin 4)) k : Finset (Fin 4)) :
          Set (Fin 4))) (fun _ ↦ 0)) = (1 / 3 : ℝ) ^ 6 := by
    rw [Fin.prod_univ_three,
      show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
      show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      hJ 0, hJ 1, hJ 2,
      show ({0, 1, 2} : Finset (Fin 4)) ∩ {0, 1, 3} = {0, 1} from by decide,
      show ({0, 1, 2} : Finset (Fin 4)) ∩ {1, 2, 3} = {1, 2} from by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ∩ {0, 1, 2} = {0, 1} from by decide,
      show ({0, 1, 3} : Finset (Fin 4)) ∩ {1, 2, 3} = {1, 3} from by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ∩ {0, 1, 2} = {1, 2} from by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ∩ {0, 1, 3} = {1, 3} from by decide,
      hp01, hp12, hp13]; ring
  dsimp only
  exact ⟨by rw [hp01, h1 0, h1 1]; norm_num, by rw [hnum, h1 1, hp01, hp12, hp13, hx]; norm_num,
    by rw [hnum, hord, h1 1]; norm_num,
    by rw [hnum, hord, h1 0, h1 1, h1 2, h1 3]; norm_num, hx⟩

end AdHocNonChordalClosure

/-! ### 2. Bias Counterexamples (`\ref{pt:exactness}`) -/

section BiasCounterexamples

private lemma edist_eq_two_of_ne_of_not_adj {W : Type*} {G : SimpleGraph W} {u m v : W}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (h1 : G.Adj u m) (h2 : G.Adj m v) :
    G.edist u v = 2 := by
  refine le_antisymm (SimpleGraph.edist_le (.cons h1 (.cons h2 .nil))) ?_
  by_contra! hlt
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne_top
  have hlen : p.length < 2 := by exact_mod_cast hp ▸ hlt
  cases p with
  | nil => exact hne rfl
  | cons hadj q => cases q with | nil => exact hnadj hadj | cons _ _ => simp at hlen

/-- Boolean adjacency predicate for the `2 × 3` grid `latSixGraph`. -/
def latSixAdj (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (u == 1 && (v == 0 || v == 3)) ||
  (u == 2 && (v == 0 || v == 3 || v == 4)) || (u == 3 && (v == 1 || v == 2 || v == 5)) ||
  (u == 4 && (v == 2 || v == 5)) || (u == 5 && (v == 3 || v == 4))

/-- Six-vertex `2 × 3` grid graph (`\motlatsix`) with columns `{0,1}`, `{2,3}`, `{4,5}`. -/
def latSixGraph : SimpleGraph (Fin 6) where
  Adj u v := latSixAdj u v = true
  symm := ⟨fun {u v} h ↦ by revert u v h; decide⟩
  loopless := ⟨by decide⟩
theorem latSixGraph_def (u v : Fin 6) : latSixGraph.Adj u v = (latSixAdj u v = true) := rfl
@[simp, grind =] theorem latSixGraph_adj {u v : Fin 6} :
    latSixGraph.Adj u v ↔ latSixAdj u v = true := Iff.rfl
instance instDecidableRelLatSixGraphAdj : DecidableRel latSixGraph.Adj := fun u v ↦
  decidable_of_iff (latSixAdj u v = true) latSixGraph_adj.symm

/-- Induced 5-node subgraph `{0, 1, 3, 4, 5}` of `latSixGraph` is isomorphic to `pathGraph 5`. -/
def latSixSubgraph_iso_pathFive :
    SimpleGraph.pathGraph 5 ≃g latSixGraph.induce ({0, 1, 3, 4, 5} : Set (Fin 6)) where
  toFun k := match k with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩
    | 3 => ⟨5, by decide⟩ | 4 => ⟨4, by decide⟩
  invFun v := match v.1 with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 4 | 5 => 3
  left_inv k := by fin_cases k <;> rfl
  right_inv v := by
    rcases v with ⟨v, hv⟩; fin_cases v <;> first | rfl | exact absurd hv (by simp)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- **Non-distance-hereditary bias counterexample**: `{0, 1, 3, 4, 5}` in `latSixGraph` has
induced distance `edist 0 4 = 4 ≠ latSixGraph.edist 0 4 = 2`. -/
theorem latSixGraph_induce_not_distHereditary :
    (latSixGraph.induce ({0, 1, 3, 4, 5} : Set (Fin 6))).edist ⟨0, by decide⟩ ⟨4, by decide⟩ = 4 ∧
      latSixGraph.edist 0 4 = 2 ∧
      (latSixGraph.induce ({0, 1, 3, 4, 5} : Set (Fin 6))).edist ⟨0, by decide⟩ ⟨4, by decide⟩ ≠
        latSixGraph.edist 0 4 := by
  have h1 : (latSixGraph.induce ({0, 1, 3, 4, 5} : Set (Fin 6))).edist
      ⟨0, by decide⟩ ⟨4, by decide⟩ = 4 := by
    change (latSixGraph.induce ({0, 1, 3, 4, 5} : Set (Fin 6))).edist
      (latSixSubgraph_iso_pathFive 0) (latSixSubgraph_iso_pathFive 4) = 4
    rw [latSixSubgraph_iso_pathFive.edist_eq 0 4, SimpleGraph.edist_pathGraph]; norm_num
  have h2 : latSixGraph.edist 0 4 = 2 :=
    edist_eq_two_of_ne_of_not_adj (m := 2) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h1, h2, by rw [h1, h2]; decide⟩

/-- Induced 3-node subgraph `{0, 1, 2}` of `cycleGraph 4` is isomorphic to `pathGraph 3`. -/
def cycleFourSubgraph_iso_pathThree :
    SimpleGraph.pathGraph 3 ≃g (SimpleGraph.cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4)) where
  toFun k := match k with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
  invFun v := match v.1 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0
  left_inv k := by fin_cases k <;> rfl
  right_inv v := by
    rcases v with ⟨v, hv⟩; fin_cases v <;> first | rfl | exact absurd hv (by simp)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- `{0, 1, 2}` in `SimpleGraph.cycleGraph 4` is distance-hereditary. -/
theorem cycleFourSubgraph_distHereditary (u v : ({0, 1, 2} : Set (Fin 4))) :
    ((SimpleGraph.cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4))).edist u v =
      (SimpleGraph.cycleGraph 4).edist u.1 v.1 := by
  obtain ⟨a, rfl⟩ := cycleFourSubgraph_iso_pathThree.surjective u
  obtain ⟨b, rfl⟩ := cycleFourSubgraph_iso_pathThree.surjective v
  rw [cycleFourSubgraph_iso_pathThree.edist_eq a b, SimpleGraph.edist_pathGraph]
  have h02 := edist_eq_two_of_ne_of_not_adj (G := SimpleGraph.cycleGraph 4) (u := 0) (m := 1)
    (v := 2) (by decide) (by decide) (by decide) (by decide)
  have h20 := edist_eq_two_of_ne_of_not_adj (G := SimpleGraph.cycleGraph 4) (u := 2) (m := 1)
    (v := 0) (by decide) (by decide) (by decide) (by decide)
  have h1 : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).Adj x y →
      (SimpleGraph.cycleGraph 4).edist x y = 1 :=
    fun _ _ hadj ↦ SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  fin_cases a <;> fin_cases b <;> dsimp [cycleFourSubgraph_iso_pathThree] <;>
    first | (simp; done) | (refine (h1 _ _ ?_).symm; decide) | rw [h02] | rw [h20]

/-- `{1}` separates `0` from `2` inside `{0, 1, 2}`, yet NOT in `SimpleGraph.cycleGraph 4`. -/
theorem not_cycleFour_separates_0_2_by_1 :
    (((SimpleGraph.cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4))).Separates
        {⟨0, by decide⟩} {⟨2, by decide⟩} {⟨1, by decide⟩}) ∧
      ¬ (SimpleGraph.cycleGraph 4).Separates {0} {2} {1} := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.separates_iff]; rintro ⟨a, ha⟩ h0 ⟨b, hb⟩ h2 p
    obtain rfl : a = 0 := congrArg Subtype.val h0
    obtain rfl : b = 2 := congrArg Subtype.val h2
    cases p with
    | @cons _ w _ hadj q =>
      rcases w with ⟨w, hw⟩
      have hw1 : w = 1 := by
        fin_cases w
        · exact absurd hadj (by simp)
        · rfl
        · exact absurd hadj (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2)
        · exact absurd hw (by simp)
      subst hw1; exact ⟨⟨1, by decide⟩, List.mem_cons_of_mem _ q.start_mem_support, rfl⟩
  · rw [SimpleGraph.separates_iff]; push Not
    let w : (SimpleGraph.cycleGraph 4).Walk 0 2 :=
      .cons (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3) (.cons (by decide) .nil)
    refine ⟨0, rfl, 2, rfl, w, fun v hv ↦ ?_⟩
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide

/-- `{1, 3}` separates `{0}` and `{2}` in `SimpleGraph.cycleGraph 4`. -/
theorem cycleFour_separates_0_2_by_1_3 : (SimpleGraph.cycleGraph 4).Separates {0} {2} {1, 3} := by
  rw [SimpleGraph.separates_iff]; rintro a rfl b rfl p
  cases p with
  | @cons _ w _ hadj q =>
    have hw : w = 1 ∨ w = 3 := by
      fin_cases w <;> first | exact absurd hadj (by decide) | exact Or.inl rfl | exact Or.inr rfl
    exact ⟨w, List.mem_cons_of_mem _ q.start_mem_support, hw⟩

private lemma c4_cm_false (S : Finset (Fin 4)) (k : ℕ)
    (hk : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      if ((0 : Fin 4) ∈ S → a = false) ∧ ((1 : Fin 4) ∈ S → b = false) ∧
          ((2 : Fin 4) ∈ S → c = false) ∧ ((3 : Fin 4) ∈ S → d = false) then
        (if a = b then 2 else 1) * (if b = c then 2 else 1) *
          (if c = d then 2 else 1) * (if d = a then 2 else 1) else 0) = k) :
    cylinderMarginal c4RingDist (S : Set (Fin 4)) (fun _ ↦ false) = (k : ℝ) / 82 := by
  have hc (p : Prop) [Decidable p] :
      ((if p then (2 : ℕ) else 1 : ℕ) : ℝ) = if p then (2 : ℝ) else 1 := by split_ifs <;> norm_num
  rw [← hk]; exact cm_fin_four_nat c4RingDist _ 82 (fun a b c d ↦ by
    rw [c4RingDist_apply, Fin.prod_univ_four]
    simp only [finFourEquiv, Equiv.coe_fn_mk, Nat.cast_mul, hc]; rfl) S false

/-- **Markov counterexample on `cycleGraph 4`**: `c4RingDist` violates conditional independence
of `{0}` and `{2}` given `{1}`. -/
theorem not_configCondIndep_c4RingDist_0_2_given_1 :
    ¬ configCondIndep isProbDist_c4RingDist {0} {2} {1} := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_c4RingDist (by simp)]
  intro h; have hval := h (fun _ ↦ false)
  rw [show ({0} ∪ {2} ∪ {1} : Set (Fin 4)) = ({0, 1, 2} : Finset (Fin 4)) by
      ext i; fin_cases i <;> simp,
    show ({0} ∪ {1} : Set (Fin 4)) = ({0, 1} : Finset (Fin 4)) by ext i; fin_cases i <;> simp,
    show ({2} ∪ {1} : Set (Fin 4)) = ({1, 2} : Finset (Fin 4)) by ext i; fin_cases i <;> simp,
    show ({1} : Set (Fin 4)) = ({1} : Finset (Fin 4)) by simp,
    c4_cm_false {0, 1, 2} 20 (by decide), c4_cm_false {1} 41 (by decide),
    c4_cm_false {0, 1} 28 (by decide), c4_cm_false {1, 2} 28 (by decide)] at hval
  norm_num at hval

end BiasCounterexamples

end Papers.arxiv_2111_07643
