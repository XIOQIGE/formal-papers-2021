module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Danyang Liu, Rong Hu, and Yaping Fang,
"Solvability of a Regular Polynomial Vector Optimization Problem without Convexity",
arXiv:2101.03739 (v1), https://arxiv.org/abs/2101.03739.
Original paper copyright (c) 2021 Danyang Liu, Rong Hu, and Yaping Fang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2101_03739.Regularity

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and Boundedness of Solutions for Regular Non-Convex PVOP

This module formalizes all results, remarks, and illustrative/separating examples of Section 5
("Existence Results for $\mathrm{PVOP}(K, f)$ with Regularity") of Danyang Liu, Rong Hu, and
Yaping Fang, *Solvability of a Regular Polynomial Vector Optimization Problem without Convexity*
(`arXiv:2101.03739v1`, compiled source `polynomial-arxiv.tex`,
lines 388–589):

- **Subsection 5.1 (Weak regularity case)**:
  - Sufficient conditions for nonemptiness of `paretoSolSet K f` via either
    `paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}` or
    `∃ i₀, polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) = {0}`
    (`nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero`,
    `nonempty_paretoSolSet_of_polyScalarSolSet_eq_singleton_zero`, and unified
    `nonempty_paretoSolSet_of_eq_singleton_zero`).
  - Concrete example showing `paretoSolSet K f` can be unbounded even when
    `paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}`
    (`example_unbounded_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero`).
  - Frank–Wolfe-type existence theorem under weak regularity and lower boundedness
    (`nonempty_paretoSolSet_of_isWeaklyRegular_of_isVecBoundedBelowOn`).
  - Preservation of existence under strictly lower-degree polynomial perturbations
    (`nonempty_paretoSolSet_add_of_eq_singleton_zero`).
- **Subsection 5.2 (Strong regularity case)**:
  - Sufficient criteria for emptiness of `weakParetoSolSet K f`
    (`weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty`,
    `weakParetoSolSet_eq_empty_of_zero_not_mem_asymptoticCone`), contrapositive nonemptiness
    (`nonempty_weakParetoSolSet_asymptoticCone_of_nonempty_weakParetoSolSet`), and
    counterexamples to the converses
    (`example_empty_weakParetoSolSet_of_zero_mem_asymptoticCone`,
    `example_nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_empty`).
  - Existence of Pareto solutions and compactness of `weakParetoSolSet K f` when
    `weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}`
    (`isCompact_weakParetoSolSet_of_eq_singleton_zero`,
    `nonempty_paretoSolSet_of_weakParetoSolSet_eq_singleton_zero`,
    `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet`).
  - Componentwise scalar-regularity corollaries
    (`nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar`,
    `nonempty_paretoSolSet_and_isBounded_weakParetoSolSet_of_forall_scalar`) and the non-convex,
    non-semi-algebraic exponential-band example
    (`example_nonconvex_nonsemialgebraic_solvable`).
  - Mixed scalar regularity example with unbounded `paretoSolSet K f`
    (`example_unbounded_paretoSolSet_of_mixed_scalar_regularity`).
  - Frank–Wolfe-type theorem under strong regularity and lower boundedness
    (`nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_isStronglyRegular`), and
    counterexample to the converse (`example_converse_existt_fails`).
  - Preservation of emptiness and existence/compactness under strictly lower-degree perturbations
    (`weakParetoSolSet_add_eq_empty_of_eq_empty`,
    `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_add`).

## Main declarations

- `Papers.«arxiv-2101.03739»` weak-regularity existence results:
  `nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_polyScalarSolSet_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_isWeaklyRegular_of_isVecBoundedBelowOn`,
  `nonempty_paretoSolSet_add_of_eq_singleton_zero`.
- `Papers.«arxiv-2101.03739»` strong-regularity emptiness, compactness, and stability:
  `weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty`,
  `nonempty_weakParetoSolSet_asymptoticCone_of_nonempty_weakParetoSolSet`,
  `weakParetoSolSet_eq_empty_of_zero_not_mem_asymptoticCone`,
  `isCompact_weakParetoSolSet_of_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_weakParetoSolSet_eq_singleton_zero`,
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet`,
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar`,
  `nonempty_paretoSolSet_and_isBounded_weakParetoSolSet_of_forall_scalar`,
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_isStronglyRegular`,
  `weakParetoSolSet_add_eq_empty_of_eq_empty`,
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_add`.
- Concrete examples in `Papers.«arxiv-2101.03739»`:
  `example_unbounded_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero`,
  `example_empty_weakParetoSolSet_of_zero_mem_asymptoticCone`,
  `example_nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_empty`,
  `example_nonconvex_nonsemialgebraic_solvable`,
  `example_unbounded_paretoSolSet_of_mixed_scalar_regularity`,
  `example_converse_existt_fails`.

## Source correspondence

Anchored to `polynomial-arxiv.tex` (`arXiv:2101.03739v1`):

- §5.1 Theorem 5.1 (`\label{exist0}`, lines 396–409):
  `nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_polyScalarSolSet_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_eq_singleton_zero`.
- §5.1 Example 5.1 (lines 413–419):
  `example_unbounded_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero`.
- §5.1 Corollary 5.1 (`\label{wexist}`, lines 423–428):
  `nonempty_paretoSolSet_of_isWeaklyRegular_of_isVecBoundedBelowOn`.
- §5.1 Theorem 5.2 (`\label{existper}`, lines 432–442):
  `nonempty_paretoSolSet_add_of_eq_singleton_zero`.
- §5.2 Theorem 5.3 (`\label{special1}`, lines 449–469):
  `weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty`.
- §5.2 Remark 5.1 (lines 471–473):
  `nonempty_weakParetoSolSet_asymptoticCone_of_nonempty_weakParetoSolSet`.
- §5.2 Example 5.2 (lines 475–479):
  `example_empty_weakParetoSolSet_of_zero_mem_asymptoticCone`.
- §5.2 Theorem 5.4 (`\label{th-fyp1}`, lines 483–485):
  `weakParetoSolSet_eq_empty_of_zero_not_mem_asymptoticCone`.
- §5.2 Remark 5.2 & Example 5.3 (lines 487–497):
  `example_nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_empty`.
- §5.2 Theorem 5.5 (`\label{existt}`, lines 503–512):
  `isCompact_weakParetoSolSet_of_eq_singleton_zero`,
  `nonempty_paretoSolSet_of_weakParetoSolSet_eq_singleton_zero`,
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet`.
- §5.2 Corollary 5.2 (`\label{simple}`, lines 516–518):
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar`,
  `nonempty_paretoSolSet_and_isBounded_weakParetoSolSet_of_forall_scalar`.
- §5.2 Example 5.4 (`\label{1}`, lines 522–529):
  `example_nonconvex_nonsemialgebraic_solvable`.
- §5.2 Remark 5.3 (`\label{rmk6.3}`) & Example 5.5 (lines 534–547):
  `example_unbounded_paretoSolSet_of_mixed_scalar_regularity`.
- §5.2 Corollary 5.3 (`\label{exist}`) & Remark 5.4 (lines 555–564):
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_isStronglyRegular`.
- §5.2 Example 5.6 (lines 569–574):
  `example_converse_existt_fails`.
- §5.2 Theorem 5.6 (`\label{empper}`, lines 579–587):
  `weakParetoSolSet_add_eq_empty_of_eq_empty`,
  `nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_add`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03739

open Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Private helpers for Section 5 -/

section PrivateHelpers

private lemma isCompact_sublevelSection_of_forall_nonpos_eq_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hnonpos : ∀ v ∈ asymptoticCone ℝ K,
      (∀ i, evalVecPoly (vecRecessionPoly f) v i ≤ 0) → v = 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCompact (sublevelSection K f x₀) := by
  let S := sublevelSection K f x₀
  have hScl : IsClosed S := isClosed_sublevelSection hKcl f x₀
  have hSbdd : Bornology.IsBounded S := by
    by_contra hSnb
    obtain ⟨xSeq, v, hxS, _, hxtop, hv_coneS, hv_norm, hx_unit⟩ :=
      Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded hSnb
    have hv_coneK : v ∈ asymptoticCone ℝ K :=
      asymptoticCone_mono (sublevelSection_subset K f x₀) hv_coneS
    have hv_nonpos : ∀ i : Fin s, evalVecPoly (vecRecessionPoly f) v i ≤ 0 := by
      intro i
      have hlim_lhs : Tendsto (fun k ↦ evalVecPoly f (xSeq k) i / ‖xSeq k‖ ^ (f i).totalDegree)
          atTop (𝓝 (evalVecPoly (vecRecessionPoly f) v i)) :=
        tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto f hxtop hx_unit i
      have hpow_top : Tendsto (fun k ↦ ‖xSeq k‖ ^ (f i).totalDegree) atTop atTop :=
        (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp (hdeg i))).comp hxtop
      have hlim_rhs : Tendsto
          (fun k ↦ evalVecPoly f x₀ i / ‖xSeq k‖ ^ (f i).totalDegree) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hpow_top
      refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ ?_
      have hle : evalVecPoly f (xSeq k) i ≤ evalVecPoly f x₀ i :=
        (mem_sublevelSection_iff.mp (hxS k)).2 i
      exact div_le_div_of_nonneg_right hle (pow_nonneg (norm_nonneg _) _)
    have hv0 : v = 0 := hnonpos v hv_coneK hv_nonpos
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  exact Metric.isCompact_of_isClosed_isBounded hScl hSbdd

private lemma nonempty_paretoSolSet_of_isCompact_sublevelSection {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty)
    (hcomp : ∀ x₀ ∈ K, IsCompact (sublevelSection K f x₀)) :
    (paretoSolSet K f).Nonempty := by
  obtain ⟨x₀, hx₀K⟩ := hKne
  have hScomp : IsCompact (sublevelSection K f x₀) := hcomp x₀ hx₀K
  have hSne : (sublevelSection K f x₀).Nonempty := ⟨x₀, self_mem_sublevelSection f hx₀K⟩
  let lam : Fin s → ℝ := fun _ ↦ (s : ℝ)⁻¹
  have hlam_pos : ∀ j : Fin s, 0 < lam j := fun _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos s))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ j : Fin s, lam j * evalVecPoly f x j
  have hg_cont : Continuous g := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_evalVecPoly f))
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hScomp.exists_isMinOn hSne hg_cont.continuousOn
  exact ⟨xStar, mem_paretoSolSet_of_mem_scalarSolSet_sublevelSection hlam_pos
    (mem_scalarSolSet_iff.mpr ⟨hxStar_mem, hxStar_min⟩)⟩

private lemma exists_frequently_atTop_fin {s : ℕ} {P : ℕ → Fin s → Prop}
    (h : ∀ k, ∃ i : Fin s, P k i) :
    ∃ i₀ : Fin s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) i₀ := by
  have hfreq : ∃ i₀ : Fin s, ∃ᶠ k in atTop, P k i₀ := by
    by_contra hnot
    push Not at hnot
    simp only [Filter.eventually_atTop] at hnot
    choose N hN using hnot
    let M : ℕ := Finset.univ.sup N
    obtain ⟨i, hi⟩ := h M
    exact hN i M (Finset.le_sup (Finset.mem_univ i)) hi
  obtain ⟨i₀, hi₀⟩ := hfreq
  exact ⟨i₀, Filter.extraction_of_frequently_atTop hi₀⟩

private lemma totalDegree_and_vecRecessionPoly_add_of_lt {n s : ℕ}
    {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hgdeg : ∀ i, (g i).totalDegree < (f i).totalDegree) :
    (∀ i, 1 ≤ (f i + g i).totalDegree) ∧ vecRecessionPoly (f + g) = vecRecessionPoly f := by
  refine ⟨fun i ↦ ?_, vecRecessionPoly_add_of_totalDegree_lt hgdeg⟩
  rw [MvPolynomial.totalDegree_add_eq_left_of_lt (hgdeg i)]
  exact hdeg i

private lemma recessionPoly_eq_of_split {n : ℕ} (p pLead pTail : MvPolynomial (Fin n) ℝ)
    {d : ℕ} (hsplit : p = pLead + pTail) (hhom : pLead.IsHomogeneous d)
    (a : Fin n → ℝ) (ha : MvPolynomial.eval a pLead ≠ 0) (htail : pTail.totalDegree < d) :
    p.totalDegree = d ∧ MvPolynomial.recessionPoly p = pLead := by
  have hne : pLead ≠ 0 := fun h0 ↦ ha (by rw [h0, map_zero])
  have hpLead_deg : pLead.totalDegree = d := hhom.totalDegree hne
  have hlt : pTail.totalDegree < pLead.totalDegree := hpLead_deg ▸ htail
  rw [hsplit]
  refine ⟨(MvPolynomial.totalDegree_add_eq_left_of_lt hlt).trans hpLead_deg, ?_⟩
  rw [MvPolynomial.recessionPoly_add_of_totalDegree_lt hlt,
    MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom hne]

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  simpa only [neg_one_smul] using MvPolynomial.totalDegree_smul_le (-1 : ℝ) p

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ (totalDegree_neg_le q))

private lemma asymptoticCone_eq_self_of_cone {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKadd : ∀ x ∈ K, ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ K) :
    asymptoticCone ℝ K = K := by
  have heq := (asymptoticCone_eq_recessionCone_of_convex ⟨0, hK0⟩ hKcl hKconv).2
  rw [heq]
  ext v
  simp only [SetLike.mem_coe, Set.mem_recessionCone]
  constructor
  · intro hv
    simpa only [zero_add, one_smul] using hv 0 hK0 1 zero_le_one
  · intro hv x hx t ht
    exact hKadd x hx v hv t ht

private lemma tendsto_toLp_fin2 {α : Type*} {l : Filter α}
    {a b : α → ℝ} {v0 v1 : ℝ}
    (ha : Tendsto a l (𝓝 v0)) (hb : Tendsto b l (𝓝 v1)) :
    Tendsto (fun k ↦ (WithLp.toLp 2 ![a k, b k] : EuclideanSpace ℝ (Fin 2)))
      l (𝓝 (WithLp.toLp 2 ![v0, v1])) := by
  have hpi : Tendsto (fun k ↦ ![a k, b k]) l (𝓝 ![v0, v1]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.tendsto).comp hpi

private lemma not_isBounded_of_seq {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hxS : ∀ t : ℝ, 0 ≤ t → x t ∈ S) (hx_ge : ∀ t : ℝ, 0 ≤ t → t ≤ |x t i|) :
    ¬ Bornology.IsBounded S := by
  intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let t : ℝ := max C 0 + 1
  have ht_nonneg : 0 ≤ t := by positivity
  have hle : t ≤ ‖x t‖ := (hx_ge t ht_nonneg).trans (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x t) i)
  have hC_le : ‖x t‖ ≤ C := hC (x t) (hxS t ht_nonneg)
  linarith [le_max_left C 0]

end PrivateHelpers

/-! ### Subsection 5.1: The weak regularity case -/

section WeakRegularityCase

/-- If `K` is nonempty and closed, every component of `f` has degree at least `1`, and
`SOL^s(K_∞, f^∞) = {0}`, then `SOL^s(K, f)` is nonempty. -/
theorem nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    (paretoSolSet K f).Nonempty := by
  refine nonempty_paretoSolSet_of_isCompact_sublevelSection hKne fun x₀ _ ↦ ?_
  refine isCompact_sublevelSection_of_forall_nonpos_eq_zero hKcl hdeg ?_ x₀
  intro v hvK hv_nonpos
  have h0_pareto : (0 : EuclideanSpace ℝ (Fin n)) ∈
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := hsol ▸ rfl
  have hv_eq_zero : ∀ i : Fin s, evalVecPoly (vecRecessionPoly f) v i = 0 := by
    intro i
    refine le_antisymm (hv_nonpos i) ?_
    by_contra hlt
    push Not at hlt
    refine (mem_paretoSolSet_iff.mp h0_pareto).2 v hvK ⟨fun j ↦ ?_, i, ?_⟩
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg j)]
      exact hv_nonpos j
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg i)]
      exact hlt
  have hv_pareto : v ∈ paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
    rw [mem_paretoSolSet_iff]
    refine ⟨hvK, fun y hy ⟨hle, i, hlt⟩ ↦ ?_⟩
    refine (mem_paretoSolSet_iff.mp h0_pareto).2 y hy ⟨fun j ↦ ?_, i, ?_⟩
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg j), ← hv_eq_zero j]
      exact hle j
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg i), ← hv_eq_zero i]
      exact hlt
  rw [hsol] at hv_pareto
  exact Set.mem_singleton_iff.mp hv_pareto

/-- If `K` is nonempty and closed, every component of `f` has degree at least `1`, and some
scalar asymptotic subproblem satisfies `SOL(K_∞, f_{i₀}^∞) = {0}`, then `SOL^s(K, f)` is
nonempty. -/
theorem nonempty_paretoSolSet_of_polyScalarSolSet_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hsol : ∃ i₀ : Fin s,
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) = {0}) :
    (paretoSolSet K f).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := hsol
  refine nonempty_paretoSolSet_of_isCompact_sublevelSection hKne fun x₀ _ ↦ ?_
  refine isCompact_sublevelSection_of_forall_nonpos_eq_zero hKcl hdeg ?_ x₀
  intro v hvK hv_nonpos
  have h0_sc : (0 : EuclideanSpace ℝ (Fin n)) ∈
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) := hi₀ ▸ rfl
  have hv_sc : v ∈ polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) := by
    rw [mem_polyScalarSolSet_iff_forall_le]
    refine ⟨hvK, fun y hy ↦ ?_⟩
    have h0_le := (mem_polyScalarSolSet_iff_forall_le.mp h0_sc).2 y hy
    rw [WithLp.ofLp_zero,
      MvPolynomial.eval_recessionPoly_zero (lt_of_lt_of_le Nat.zero_lt_one (hdeg i₀))] at h0_le
    simpa only [evalVecPoly_apply, vecRecessionPoly_apply] using (hv_nonpos i₀).trans h0_le
  rw [hi₀] at hv_sc
  exact Set.mem_singleton_iff.mp hv_sc

/-- Unified existence theorem under weak-regularity-type conditions: if `K` is nonempty and
closed, every component of `f` has degree at least `1`, and either `SOL^s(K_∞, f^∞) = {0}` or
`SOL(K_∞, f_{i₀}^∞) = {0}` for some `i₀`, then `SOL^s(K, f)` is nonempty. -/
theorem nonempty_paretoSolSet_of_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} ∨
      ∃ i₀ : Fin s,
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) = {0}) :
    (paretoSolSet K f).Nonempty := by
  rcases hsol with hvec | hsc
  · exact nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero
      hKne hKcl hdeg hvec
  · exact nonempty_paretoSolSet_of_polyScalarSolSet_eq_singleton_zero
      hKne hKcl hdeg hsc

/-- Concrete example showing that `SOL^s(K, f)` can be unbounded when `SOL^s(K_∞, f^∞) = {0}`:
`f(x₁, x₂) = (x₁² - x₂ - 1, x₂³ + 1)` on `K = {(x₁, x₂) : 0 ≤ x₁ ≤ x₂}`. -/
theorem example_unbounded_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 - MvPolynomial.C 1,
      MvPolynomial.X 1 ^ 3 + MvPolynomial.C 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1}
    asymptoticCone ℝ K = K ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 2 ∧
      vecRecessionPoly f 1 = MvPolynomial.X 1 ^ 3 ∧
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} ∧
      {x : EuclideanSpace ℝ (Fin 2) | x ∈ K ∧ x 0 = 0 ∧ 0 ≤ x 1} ⊆ paretoSolSet K f ∧
      ¬ Bornology.IsBounded (paretoSolSet K f) := by
  intro f K
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦ by
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]
  have hK_cone : asymptoticCone ℝ K = K := by
    refine asymptoticCone_eq_self_of_cone (by simp [K]) ?_ hKconv ?_
    · have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ x 1} := rfl
      rw [heq]
      exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous
          (EuclideanSpace.proj (1 : Fin 2)).continuous)
    · intro x hx v hv t ht
      refine ⟨add_nonneg hx.1 (mul_nonneg ht hv.1), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2, hv.2]
  have hrec0 : vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 2 := by
    refine (recessionPoly_eq_of_split (f 0) (MvPolynomial.X 0 ^ 2)
      (-MvPolynomial.X 1 - MvPolynomial.C 1) ?_
      (MvPolynomial.isHomogeneous_X_pow 0 2) ![1, 0] (by simp) ?_).2
    · simp only [f, Matrix.cons_val_zero]; ring
    · have h1 : (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        (totalDegree_neg_le _).trans (by simp)
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle := (totalDegree_sub_le_max _ _).trans (max_le h1 h2)
      omega
  have hrec1 : vecRecessionPoly f 1 = MvPolynomial.X 1 ^ 3 := by
    refine (recessionPoly_eq_of_split (f 1) (MvPolynomial.X 1 ^ 3) (MvPolynomial.C 1) rfl
      (MvPolynomial.isHomogeneous_X_pow 1 3) ![0, 1] (by simp) (by simp)).2
  have hpareto_cone : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} := by
    rw [hK_cone]
    ext x
    rw [mem_paretoSolSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_contra hx0
      have hx1_pos : 0 < x 1 := by
        by_contra hle
        have hx1_zero : x 1 = 0 := le_antisymm (not_lt.mp hle) (hxK.1.trans hxK.2)
        have hx0_zero : x 0 = 0 := le_antisymm (hx1_zero ▸ hxK.2) hxK.1
        exact hx0 (by ext i; fin_cases i <;> simp [hx0_zero, hx1_zero])
      have hle : ∀ i : Fin 2, evalVecPoly (vecRecessionPoly f) 0 i ≤
          evalVecPoly (vecRecessionPoly f) x i := fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, evalVecPoly_apply, hrec0, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact sq_nonneg (x 0)
        · simp only [Fin.mk_one, evalVecPoly_apply, hrec1, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact pow_nonneg (hxK.1.trans hxK.2) 3
      have hlt1 : evalVecPoly (vecRecessionPoly f) 0 1 <
          evalVecPoly (vecRecessionPoly f) x 1 := by
        simp only [evalVecPoly_apply, hrec1, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact pow_pos hx1_pos 3
      exact hnot 0 (by simp [K]) ⟨hle, 1, hlt1⟩
    · rintro rfl
      refine ⟨by simp [K], fun y hy ⟨_, i, hlt⟩ ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, evalVecPoly_apply, hrec0, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hlt
        linarith [sq_nonneg (y 0)]
      · simp only [Fin.mk_one, evalVecPoly_apply, hrec1, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hlt
        linarith [pow_nonneg (hy.1.trans hy.2) 3]
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | x ∈ K ∧ x 0 = 0 ∧ 0 ≤ x 1} ⊆ paretoSolSet K f := by
    rintro xStar ⟨hxStarK, hx0, hx1⟩
    rw [mem_paretoSolSet_iff]
    refine ⟨hxStarK, fun x hxK ⟨hle, _, hlt⟩ ↦ ?_⟩
    have hle0 := hle 0
    have hle1 := hle 1
    simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, hx0] at hle0 hle1
    have hx_le : x 1 ≤ xStar 1 :=
      (pow_le_pow_iff_left₀ (hxK.1.trans hxK.2) hx1 (by norm_num : 3 ≠ 0)).mp (by linarith)
    have hx_eq1 : x 1 = xStar 1 := by nlinarith [sq_nonneg (x 0)]
    have hx_eq0 : x 0 = 0 := by nlinarith
    have heq_x : x = xStar := by
      ext j; fin_cases j <;> simp [hx0, hx_eq0, hx_eq1]
    rw [heq_x] at hlt
    exact lt_irrefl _ hlt
  have hnb : ¬ Bornology.IsBounded (paretoSolSet K f) :=
    not_isBounded_of_seq (1 : Fin 2) (fun t ↦ WithLp.toLp 2 ![0, t])
      (fun t ht ↦ hsub ⟨⟨le_rfl, ht⟩, rfl, ht⟩) (fun t ht ↦ by simp [abs_of_nonneg ht])
  exact ⟨hK_cone, hrec0, hrec1, hpareto_cone, hsub, hnb⟩

/-- **Frank–Wolfe-type existence theorem (weak regularity)**: if `K` is nonempty and closed,
every component of `f` has degree at least `1`, `PVOP(K, f)` is weakly regular, and `f` is bounded
from below on `K`, then `SOL^s(K, f)` is nonempty. -/
theorem nonempty_paretoSolSet_of_isWeaklyRegular_of_isVecBoundedBelowOn {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hreg : IsWeaklyRegular K f) (hbdd : IsVecBoundedBelowOn K (evalVecPoly f)) :
    (paretoSolSet K f).Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) :=
    zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn hKne hdeg hbdd
  have hne : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩
  have hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} :=
    (isWeaklyRegular_iff_empty_or_singleton_zero.mp hreg).resolve_left hne
  exact nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_singleton_zero
    hKne hKcl hdeg hsol

/-- Preservation of existence of Pareto solutions under strictly lower-degree perturbations:
when `K` is nonempty and closed, every component of `f` has degree at least `1`,
`deg g_i < deg f_i` for every `i`, and either `SOL^s(K_∞, f^∞) = {0}` or
`SOL(K_∞, f_{i₀}^∞) = {0}` for some `i₀`, the perturbed problem `SOL^s(K, f + g)` is nonempty.
-/
theorem nonempty_paretoSolSet_add_of_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hgdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} ∨
      ∃ i₀ : Fin s,
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) = {0}) :
    (paretoSolSet K (f + g)).Nonempty := by
  obtain ⟨hdeg_add, hrec_eq⟩ := totalDegree_and_vecRecessionPoly_add_of_lt hdeg hgdeg
  have hsol_add : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (f + g)) = {0} ∨
      ∃ i₀ : Fin s,
        polyScalarSolSet (asymptoticCone ℝ K)
          (MvPolynomial.recessionPoly ((f + g) i₀)) = {0} := by
    rcases hsol with hvec | ⟨i₀, hsc⟩
    · exact Or.inl (by rwa [hrec_eq])
    · refine Or.inr ⟨i₀, ?_⟩
      simpa only [Pi.add_apply, MvPolynomial.recessionPoly_add_of_totalDegree_lt (hgdeg i₀)]
        using hsc
  exact nonempty_paretoSolSet_of_eq_singleton_zero hKne hKcl hdeg_add hsol_add

end WeakRegularityCase

/-! ### Subsection 5.2: The strong regularity case -/

section StrongRegularityCase

/-- If `K` is nonempty, every component of `f` has degree at least `1`, and
`SOL^w(K_∞, f^∞) = ∅`, then `SOL^w(K, f) = ∅`. -/
theorem weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅) :
    weakParetoSolSet K f = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  have h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) :=
    (weakParetoSolSet_asymptoticCone_eq_empty_iff hKne hdeg).mp hempty
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
    zero_mem_asymptoticCone.mpr hKne
  rw [mem_weakParetoSolSet_iff_sub_not_mem] at h0_not
  push Not at h0_not
  obtain ⟨v₁, hv₁K, hv₁_lt⟩ := h0_not h0K
  have hv₁_neg : ∀ i : Fin s, evalVecPoly (vecRecessionPoly f) v₁ i < 0 := fun i ↦ by
    have hi := hv₁_lt i
    rwa [evalVecPoly_vecRecessionPoly_zero (hdeg i), sub_zero] at hi
  obtain ⟨t, x, ht_pos, ht_top, hxK, hx_tend⟩ := mem_asymptoticCone_iff_seq.mp hv₁K
  have hcoord : ∀ k : ℕ, ∃ i : Fin s, evalVecPoly f x₀ i ≤ evalVecPoly f (x k) i := fun k ↦
    (mem_weakParetoSolSet_iff.mp hx₀).2 (x k) (hxK k)
  obtain ⟨i₀, φ, hφ_mono, hφ_le⟩ := exists_frequently_atTop_fin hcoord
  have ht_sub : Tendsto (t ∘ φ) atTop atTop := ht_top.comp hφ_mono.tendsto_atTop
  have hx_sub : Tendsto (fun k ↦ (t (φ k))⁻¹ • x (φ k)) atTop (𝓝 v₁) :=
    hx_tend.comp hφ_mono.tendsto_atTop
  have hlim_rhs : Tendsto
      (fun k ↦ evalVecPoly f (x (φ k)) i₀ / (t (φ k)) ^ (f i₀).totalDegree)
      atTop (𝓝 (evalVecPoly (vecRecessionPoly f) v₁ i₀)) :=
    tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto f ht_sub hx_sub i₀
  have hpow_top : Tendsto (fun k ↦ (t (φ k)) ^ (f i₀).totalDegree) atTop atTop :=
    (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp (hdeg i₀))).comp ht_sub
  have hlim_lhs : Tendsto
      (fun k ↦ evalVecPoly f x₀ i₀ / (t (φ k)) ^ (f i₀).totalDegree) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow_top
  have hnonneg : 0 ≤ evalVecPoly (vecRecessionPoly f) v₁ i₀ :=
    le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦
      div_le_div_of_nonneg_right (hφ_le k) (pow_nonneg (ht_pos (φ k)).le _)
  exact not_lt_of_ge hnonneg (hv₁_neg i₀)

/-- Contrapositive necessity condition: if `K` is nonempty, every component of `f` has degree at
least `1`, and `SOL^w(K, f)` is nonempty, then `SOL^w(K_∞, f^∞)` is nonempty. -/
theorem nonempty_weakParetoSolSet_asymptoticCone_of_nonempty_weakParetoSolSet {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hne : (weakParetoSolSet K f).Nonempty) :
    (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have hempty := weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty hKne hdeg hnot
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

/-- Concrete example showing that `0 ∈ SOL^w(K_∞, f^∞)` (hence `SOL^w(K_∞, f^∞) ≠ ∅`) does
not imply `SOL^w(K, f) ≠ ∅`: `f₁(x₁, x₂) = (x₁⁴ x₂⁴ - 1)² + x₁⁴`,
`f₂(x₁, x₂) = (x₁² x₂² - 1)² + x₁²` on `K = ℝ²`. -/
theorem example_empty_weakParetoSolSet_of_zero_mem_asymptoticCone :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 - MvPolynomial.C 1) ^ 2 +
        MvPolynomial.X 0 ^ 4,
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.C 1) ^ 2 +
        MvPolynomial.X 0 ^ 2]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    asymptoticCone ℝ K = K ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 8 ∧
      vecRecessionPoly f 1 = MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ∧
      weakParetoSolSet K f = ∅ := by
  intro f K
  have hK_cone : asymptoticCone ℝ K = K := by
    refine asymptoticCone_eq_self_of_cone (Set.mem_univ 0) isClosed_univ convex_univ ?_
    intro _ _ _ _ _ _
    exact Set.mem_univ _
  have hrec0 : vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 8 := by
    refine (recessionPoly_eq_of_split (f 0) (MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 8)
      (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4)) +
        MvPolynomial.X 0 ^ 4 + MvPolynomial.C 1) ?_
      ((MvPolynomial.isHomogeneous_X_pow 0 8).mul (MvPolynomial.isHomogeneous_X_pow 1 8))
      ![1, 1] (by simp) ?_).2
    · simp only [f, Matrix.cons_val_zero, map_ofNat, map_one]; ring
    · have h1 : (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4)) :
          MvPolynomial (Fin 2) ℝ).totalDegree ≤ 8 := by
        refine (totalDegree_neg_le _).trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
        have hm : (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 :
            MvPolynomial (Fin 2) ℝ).totalDegree ≤ 8 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        simpa using hm
      have h2 : (MvPolynomial.X 0 ^ 4 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 := by simp
      have h3 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h12 : (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4)) +
          MvPolynomial.X 0 ^ 4 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 8 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h1 (by omega))
      have hle : (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4)) +
          MvPolynomial.X 0 ^ 4 + MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 8 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h12 (by omega))
      omega
  have hrec1 : vecRecessionPoly f 1 = MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 := by
    refine (recessionPoly_eq_of_split (f 1) (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4)
      (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) +
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C 1) ?_
      ((MvPolynomial.isHomogeneous_X_pow 0 4).mul (MvPolynomial.isHomogeneous_X_pow 1 4))
      ![1, 1] (by simp) ?_).2
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, map_ofNat, map_one]; ring
    · have h1 : (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) :
          MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 := by
        refine (totalDegree_neg_le _).trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
        have hm : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 :
            MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        simpa using hm
      have h2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by simp
      have h3 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h12 : (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) +
          MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h1 (by omega))
      have hle : (-(MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) +
          MvPolynomial.X 0 ^ 2 + MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h12 (by omega))
      omega
  have h0_weak : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
    rw [hK_cone, mem_weakParetoSolSet_iff]
    refine ⟨Set.mem_univ 0, fun x _ ↦ ⟨0, ?_⟩⟩
    simp only [evalVecPoly_apply, hrec0, map_mul, map_pow, MvPolynomial.eval_X,
      WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  have hempty : weakParetoSolSet K f = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hpos0 : 0 < evalVecPoly f x 0 := by
      simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, map_add, map_pow, map_sub, map_mul,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      by_cases hx0 : x 0 = 0
      · simp [hx0]
      · have hx0_sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        have hx0_four : 0 < x 0 ^ 4 := by positivity
        nlinarith [sq_nonneg (x 0 ^ 4 * x 1 ^ 4 - 1)]
    have hpos1 : 0 < evalVecPoly f x 1 := by
      simp only [evalVecPoly_apply, f, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_pow,
        map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      by_cases hx0 : x 0 = 0
      · simp [hx0]
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        nlinarith [sq_nonneg (x 0 ^ 2 * x 1 ^ 2 - 1)]
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 4) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 4 ≠ 0)] using hinv.pow 4
    have hlim1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hinv.pow 2
    obtain ⟨m, hm0, hm1⟩ :=
      ((hlim0.eventually (eventually_lt_nhds hpos0)).and
        (hlim1.eventually (eventually_lt_nhds hpos1))).exists
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((m : ℝ) + 1)⁻¹, (m : ℝ) + 1]
    have hne_m : (m : ℝ) + 1 ≠ 0 := by positivity
    obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp hx).2 y (Set.mem_univ y)
    fin_cases i
    · have hy0 : evalVecPoly f y 0 = ((m : ℝ) + 1)⁻¹ ^ 4 := by
        simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, map_add, map_pow, map_sub, map_mul,
          MvPolynomial.eval_X, MvPolynomial.eval_C, y, Matrix.cons_val_one]
        rw [← mul_pow, inv_mul_cancel₀ hne_m, one_pow, sub_self]
        norm_num
      simp only [Fin.zero_eta] at hi
      linarith
    · have hy1 : evalVecPoly f y 1 = ((m : ℝ) + 1)⁻¹ ^ 2 := by
        simp only [evalVecPoly_apply, f, Matrix.cons_val_one, Matrix.cons_val_zero, map_add,
          map_pow, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, y]
        rw [← mul_pow, inv_mul_cancel₀ hne_m, one_pow, sub_self]
        norm_num
      simp only [Fin.mk_one] at hi
      linarith
  exact ⟨hK_cone, hrec0, hrec1, h0_weak, hempty⟩

/-- If `K` is nonempty, every component of `f` has degree at least `1`, and `0 ∉ SOL^w(K_∞, f^∞)`,
then `SOL^w(K, f) = ∅`. -/
theorem weakParetoSolSet_eq_empty_of_zero_not_mem_asymptoticCone {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) :
    weakParetoSolSet K f = ∅ :=
  weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty hKne hdeg
    ((weakParetoSolSet_asymptoticCone_eq_empty_iff hKne hdeg).mpr h0)

/-- Concrete example showing that `SOL^s(K_∞, f^∞)` may be empty even when `SOL^s(K, f)` is
nonempty: `f₁(x₁, x₂) = -x₂² - 1`, `f₂(x₁, x₂) = -x₁³ + x₂ + 1` on
`K = {(x₁, x₂) : 0 ≤ x₁ ≤ 1, 2 ≤ x₂}`. -/
theorem example_nonempty_paretoSolSet_of_paretoSolSet_asymptoticCone_eq_empty :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      -(MvPolynomial.X 1 ^ 2) - MvPolynomial.C 1,
      -(MvPolynomial.X 0 ^ 3) + MvPolynomial.X 1 + MvPolynomial.C 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 2 ≤ x 1}
    asymptoticCone ℝ K = {v | v 0 = 0 ∧ 0 ≤ v 1} ∧
      vecRecessionPoly f 0 = -(MvPolynomial.X 1 ^ 2) ∧
      vecRecessionPoly f 1 = -(MvPolynomial.X 0 ^ 3) ∧
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ ∧
      WithLp.toLp 2 ![1, 2] ∈ paretoSolSet K f := by
  intro f K
  have hK_cone : asymptoticCone ℝ K = {v | v 0 = 0 ∧ 0 ≤ v 1} := by
    ext v
    rw [mem_asymptoticCone_iff_seq]
    constructor
    · rintro ⟨t, x, ht_pos, ht_top, hxK, hx_tend⟩
      have h0 : Tendsto (fun k ↦ ((t k)⁻¹ • x k) 0) atTop (𝓝 (v 0)) :=
        (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hx_tend
      have h1 : Tendsto (fun k ↦ ((t k)⁻¹ • x k) 1) atTop (𝓝 (v 1)) :=
        (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hx_tend
      have hinv0 : Tendsto (fun k ↦ (t k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht_top
      have hv0_ge : 0 ≤ v 0 := ge_of_tendsto h0 (Eventually.of_forall fun k ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (ht_pos k)).le (hxK k).1)
      have hv0_le : v 0 ≤ 0 := le_of_tendsto_of_tendsto' h0 hinv0 fun k ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        have hle := mul_le_mul_of_nonneg_left (hxK k).2.1 (inv_pos.mpr (ht_pos k)).le
        simpa only [mul_one] using hle
      have hv1_ge : 0 ≤ v 1 := ge_of_tendsto h1 (Eventually.of_forall fun k ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (ht_pos k)).le (by linarith [(hxK k).2.2]))
      exact ⟨le_antisymm hv0_le hv0_ge, hv1_ge⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ WithLp.toLp 2 ![0, ((k : ℝ) + 1) * v 1 + 2],
        fun k ↦ by positivity,
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, fun k ↦ ?_, ?_⟩
      · simp only [K, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨le_rfl, zero_le_one, by nlinarith [hv1, (show (0 : ℝ) ≤ k by positivity)]⟩
      · have hlim1 : Tendsto (fun k : ℕ ↦ v 1 + 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 (v 1 + 2 * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        rw [mul_zero, add_zero] at hlim1
        have hlim := tendsto_toLp_fin2 (l := atTop) (tendsto_const_nhds (x := (0 : ℝ))) hlim1
        have hv_eq : WithLp.toLp 2 ![0, v 1] = v := by
          ext j; fin_cases j <;> simp [hv0]
        rw [hv_eq] at hlim
        refine hlim.congr fun k ↦ ?_
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        ext j
        fin_cases j
        · simp
        · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          field_simp [hne]
  have hrec0 : vecRecessionPoly f 0 = -(MvPolynomial.X 1 ^ 2) := by
    refine (recessionPoly_eq_of_split (f 0) (-(MvPolynomial.X 1 ^ 2)) (-(MvPolynomial.C 1)) ?_
      (MvPolynomial.isHomogeneous_X_pow 1 2).neg ![0, 1] (by simp) ?_).2
    · simp only [f, Matrix.cons_val_zero]; ring
    · have hle : (-(MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 0 :=
        (totalDegree_neg_le _).trans (by simp)
      omega
  have hrec1 : vecRecessionPoly f 1 = -(MvPolynomial.X 0 ^ 3) := by
    refine (recessionPoly_eq_of_split (f 1) (-(MvPolynomial.X 0 ^ 3))
      (MvPolynomial.X 1 + MvPolynomial.C 1) ?_
      (MvPolynomial.isHomogeneous_X_pow 0 3).neg ![1, 0] (by simp) ?_).2
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle := (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
      omega
  have hempty : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    rw [hK_cone, mem_paretoSolSet_iff] at hv
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, v 1 + 1]
    have hw_mem : w ∈ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ 0 ≤ v 1} :=
      ⟨rfl, by
        dsimp only [w]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [hv.1.2]⟩
    refine hv.2 w hw_mem ⟨fun i ↦ ?_, 0, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, evalVecPoly_apply, hrec0, map_neg, map_pow, MvPolynomial.eval_X,
          w, Matrix.cons_val_one, Matrix.cons_val_zero]
        nlinarith [hv.1.2]
      · simp only [Fin.mk_one, evalVecPoly_apply, hrec1, map_neg, map_pow, MvPolynomial.eval_X,
          w, Matrix.cons_val_zero, hv.1.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, neg_zero, le_rfl]
    · simp only [evalVecPoly_apply, hrec0, map_neg, map_pow, MvPolynomial.eval_X, w,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [hv.1.2]
  have hmem : WithLp.toLp 2 ![1, 2] ∈ paretoSolSet K f := by
    rw [mem_paretoSolSet_iff]
    refine ⟨by simp [K], fun x hxK ⟨hle, _, hlt⟩ ↦ ?_⟩
    have hle0 := hle 0
    have hle1 := hle 1
    simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      map_add, map_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C] at hle0 hle1
    have hx1_le : x 1 ≤ 2 := by
      have h1 : x 0 ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hxK.1 hxK.2.1 3
      linarith
    have hx1_eq : x 1 = 2 := le_antisymm hx1_le hxK.2.2
    have hx0_eq : x 0 = 1 := le_antisymm hxK.2.1 (by
      by_contra hlt1
      have h1 : x 0 ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ (not_le.mp hlt1) hxK.1 (by norm_num)
      linarith)
    have heq : x = WithLp.toLp 2 ![1, 2] := by
      ext j; fin_cases j <;> simp [hx0_eq, hx1_eq]
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hK_cone, hrec0, hrec1, hempty, hmem⟩

/-- Compactness of `SOL^w(K, f)` under `SOL^w(K_∞, f^∞) = {0}` when `K` is closed and every
component of `f` has degree at least `1`. -/
theorem isCompact_weakParetoSolSet_of_eq_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hweak : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    IsCompact (weakParetoSolSet K f) := by
  have hs_ne : s ≠ 0 := by
    intro hs
    subst hs
    have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := hweak ▸ rfl
    have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
      (weakParetoSolSet_subset _ _) h0_weak
    obtain ⟨i, _⟩ := (mem_weakParetoSolSet_iff.mp h0_weak).2 0 h0K
    exact Fin.elim0 i
  let _ : NeZero s := ⟨hs_ne⟩
  have hscalar := (weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff hdeg).mp hweak
  have hcl : IsClosed (weakParetoSolSet K f) := isClosed_weakParetoSolSet hKcl f
  have hbdd : Bornology.IsBounded (weakParetoSolSet K f) := by
    by_contra hnb
    obtain ⟨ySeq, v, hyW, _, hytop, hv_coneW, hv_norm, hy_unit⟩ :=
      Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded hnb
    have hv_coneK : v ∈ asymptoticCone ℝ K :=
      asymptoticCone_mono (weakParetoSolSet_subset K f) hv_coneW
    let y₀ := ySeq 0
    have hy₀K : y₀ ∈ K := weakParetoSolSet_subset K f (hyW 0)
    have hcoord : ∀ k : ℕ, ∃ i : Fin s, evalVecPoly f (ySeq k) i ≤ evalVecPoly f y₀ i :=
      fun k ↦ (mem_weakParetoSolSet_iff.mp (hyW k)).2 y₀ hy₀K
    obtain ⟨i₀, φ, hφ_mono, hφ_le⟩ := exists_frequently_atTop_fin hcoord
    have htop_sub : Tendsto (fun k ↦ ‖ySeq (φ k)‖) atTop atTop :=
      hytop.comp hφ_mono.tendsto_atTop
    have hunit_sub : Tendsto (fun k ↦ ‖ySeq (φ k)‖⁻¹ • ySeq (φ k)) atTop (𝓝 v) :=
      hy_unit.comp hφ_mono.tendsto_atTop
    have hlim_lhs : Tendsto
        (fun k ↦ evalVecPoly f (ySeq (φ k)) i₀ / ‖ySeq (φ k)‖ ^ (f i₀).totalDegree)
        atTop (𝓝 (evalVecPoly (vecRecessionPoly f) v i₀)) :=
      tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto f htop_sub hunit_sub i₀
    have hpow_top : Tendsto (fun k ↦ ‖ySeq (φ k)‖ ^ (f i₀).totalDegree) atTop atTop :=
      (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp (hdeg i₀))).comp htop_sub
    have hlim_rhs : Tendsto
        (fun k ↦ evalVecPoly f y₀ i₀ / ‖ySeq (φ k)‖ ^ (f i₀).totalDegree) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow_top
    have hv_nonpos : evalVecPoly (vecRecessionPoly f) v i₀ ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦
        div_le_div_of_nonneg_right (hφ_le k) (pow_nonneg (norm_nonneg _) _)
    have h0_sc : (0 : EuclideanSpace ℝ (Fin n)) ∈
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) :=
      (hscalar i₀) ▸ rfl
    have hv_sc : v ∈ polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) := by
      rw [mem_polyScalarSolSet_iff_forall_le]
      refine ⟨hv_coneK, fun y hy ↦ ?_⟩
      have h0_le := (mem_polyScalarSolSet_iff_forall_le.mp h0_sc).2 y hy
      rw [WithLp.ofLp_zero,
        MvPolynomial.eval_recessionPoly_zero (lt_of_lt_of_le Nat.zero_lt_one (hdeg i₀))] at h0_le
      simpa only [evalVecPoly_apply, vecRecessionPoly_apply] using hv_nonpos.trans h0_le
    rw [hscalar i₀, Set.mem_singleton_iff] at hv_sc
    rw [hv_sc, norm_zero] at hv_norm
    norm_num at hv_norm
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

/-- Nonemptiness of `SOL^s(K, f)` under `SOL^w(K_∞, f^∞) = {0}` when `s ≥ 1`, `K` is nonempty
and closed, and every component of `f` has degree at least `1`. -/
theorem nonempty_paretoSolSet_of_weakParetoSolSet_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hweak : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    (paretoSolSet K f).Nonempty := by
  have hscalar := (weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff hdeg).mp hweak
  exact nonempty_paretoSolSet_of_polyScalarSolSet_eq_singleton_zero
    hKne hKcl hdeg ⟨0, hscalar 0⟩

/-- If `s ≥ 1`, `K` is nonempty and closed, every component of `f` has degree at least `1`, and
`SOL^w(K_∞, f^∞) = {0}`, then `SOL^s(K, f)` is nonempty and `SOL^w(K, f)` is compact. -/
theorem nonempty_paretoSolSet_and_isCompact_weakParetoSolSet {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hweak : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    (paretoSolSet K f).Nonempty ∧ IsCompact (weakParetoSolSet K f) :=
  ⟨nonempty_paretoSolSet_of_weakParetoSolSet_eq_singleton_zero hKne hKcl hdeg hweak,
    isCompact_weakParetoSolSet_of_eq_singleton_zero hKcl hdeg hweak⟩

/-- Componentwise scalar regularity yields nonemptiness of `SOL^s(K, f)` and compactness of
`SOL^w(K, f)`. -/
theorem nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hscalar : ∀ i : Fin s,
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) = {0}) :
    (paretoSolSet K f).Nonempty ∧ IsCompact (weakParetoSolSet K f) :=
  nonempty_paretoSolSet_and_isCompact_weakParetoSolSet hKne hKcl hdeg
    ((weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff hdeg).mpr hscalar)

/-- If `s ≥ 1`, `K` is nonempty and closed, every component of `f` has degree at least `1`, and
`SOL(K_∞, f_i^∞) = {0}` for each `i`, then `SOL^s(K, f)` is nonempty and `SOL^w(K, f)` is
bounded. -/
theorem nonempty_paretoSolSet_and_isBounded_weakParetoSolSet_of_forall_scalar {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hscalar : ∀ i : Fin s,
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) = {0}) :
    (paretoSolSet K f).Nonempty ∧ Bornology.IsBounded (weakParetoSolSet K f) :=
  let h := nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar
    hKne hKcl hdeg hscalar
  ⟨h.1, h.2.isBounded⟩

/-- Concrete non-convex, non-semi-algebraic solvable problem:
`f₁(x₁, x₂) = x₂³ - x₁² - x₁ x₂ + 1`, `f₂(x₁, x₂) = x₂² - x₁ - 1` on
`K = {(x₁, x₂) : 1 ≤ x₁, x₁ - 1 ≤ x₂ ≤ exp (x₁ - 1)}`. -/
theorem example_nonconvex_nonsemialgebraic_solvable :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C 1,
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 - MvPolynomial.C 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 1 ≤ x 0 ∧ x 0 - 1 ≤ x 1 ∧ x 1 ≤ Real.exp (x 0 - 1)}
    IsClosed K ∧
      ¬ Convex ℝ K ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ evalVecPoly f x 0) ∧
      vecRecessionPoly f 0 = MvPolynomial.X 1 ^ 3 ∧
      vecRecessionPoly f 1 = MvPolynomial.X 1 ^ 2 ∧
      asymptoticCone ℝ K = {v | 0 ≤ v 0 ∧ v 0 ≤ v 1} ∧
      (∀ i : Fin 2,
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) = {0}) ∧
      (paretoSolSet K f).Nonempty ∧
      IsCompact (weakParetoSolSet K f) := by
  intro f K
  have hKcl : IsClosed K := by
    have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} ∩
        ({x : EuclideanSpace ℝ (Fin 2) | x 0 - 1 ≤ x 1} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ Real.exp (x 0 - 1)}) := rfl
    rw [heq]
    have hp0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hp1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_le continuous_const hp0).inter
      ((isClosed_le (hp0.sub continuous_const) hp1).inter
        (isClosed_le hp1 (hp0.sub continuous_const).rexp))
  have hK_not_conv : ¬ Convex ℝ K := by
    intro hconv
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, Real.exp 2]
    have ha : a ∈ K := by
      simp only [K, Set.mem_ofPred_eq, a, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
        Real.exp_zero]
      norm_num
    have hb : b ∈ K := by
      simp only [K, Set.mem_ofPred_eq, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      norm_num
      linarith
    have hm := hconv ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hupper := hm.2.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hupper
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.exp_add (1 : ℝ) 1
    have hpow : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * Real.exp 2 ≤ Real.exp 1 := by
      convert hupper using 1; ring_nf
    have hsq : (Real.exp 1 - 1) ^ 2 ≤ 0 := by linarith [hexp2]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hf0_not_conv : ¬ ConvexOn ℝ Set.univ (fun x ↦ evalVecPoly f x 0) := by
    intro hconv
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hineq := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by
      ext i; fin_cases i <;> simp [a, b]
    rw [hmid] at hineq
    simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, map_add, map_sub, map_pow, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, WithLp.ofLp_zero, Pi.zero_apply, a, b,
      Matrix.cons_val_one] at hineq
    norm_num at hineq
  have hrec0 : (f 0).totalDegree = 3 ∧ vecRecessionPoly f 0 = MvPolynomial.X 1 ^ 3 := by
    refine recessionPoly_eq_of_split (f 0) (MvPolynomial.X 1 ^ 3)
      (-(MvPolynomial.X 0 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 1) ?_
      (MvPolynomial.isHomogeneous_X_pow 1 3) ![0, 1] (by simp) ?_
    · simp only [f, Matrix.cons_val_zero]; ring
    · have h1 : (-(MvPolynomial.X 0 ^ 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
        (totalDegree_neg_le _).trans (by simp)
      have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have h3 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h12 : (-(MvPolynomial.X 0 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
        (totalDegree_sub_le_max _ _).trans (max_le h1 h2)
      have hle : (-(MvPolynomial.X 0 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h12 (by omega))
      omega
  have hrec1 : (f 1).totalDegree = 2 ∧ vecRecessionPoly f 1 = MvPolynomial.X 1 ^ 2 := by
    refine recessionPoly_eq_of_split (f 1) (MvPolynomial.X 1 ^ 2)
      (-MvPolynomial.X 0 - MvPolynomial.C 1) ?_
      (MvPolynomial.isHomogeneous_X_pow 1 2) ![0, 1] (by simp) ?_
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · have h1 : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        (totalDegree_neg_le _).trans (by simp)
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle := (totalDegree_sub_le_max _ _).trans (max_le h1 h2)
      omega
  have hpos_dir : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 < v 0 → v 0 ≤ v 1 → v ∈ asymptoticCone ℝ K := by
    intro v hv0 hv01
    rw [mem_asymptoticCone_iff_seq]
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (4 * v 1 / v 0 ^ 2)
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) + (K₀ : ℝ) + 1
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![t k * v 0 + 1, t k * v 1]
    have ht_top : Tendsto t atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    refine ⟨t, x, fun k ↦ by positivity, ht_top, fun k ↦ ?_, ?_⟩
    · simp only [K, Set.mem_ofPred_eq, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      have htk_pos : 0 < t k := by positivity
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have hsub : t k * v 0 + 1 - 1 = t k * v 0 := by ring
      rw [hsub]
      have hu_nonneg : 0 ≤ t k * v 0 / 2 := by positivity
      have hexp_half : t k * v 0 / 2 ≤ Real.exp (t k * v 0 / 2) := by
        linarith [Real.add_one_le_exp (t k * v 0 / 2)]
      have hsq : (t k * v 0 / 2) ^ 2 ≤ Real.exp (t k * v 0 / 2) ^ 2 :=
        pow_le_pow_left₀ hu_nonneg hexp_half 2
      have hexp_sq : Real.exp (t k * v 0 / 2) ^ 2 = Real.exp (t k * v 0) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [hexp_sq] at hsq
      have htk_ge : 4 * v 1 / v 0 ^ 2 ≤ t k := hK₀.trans (by
        change (K₀ : ℝ) ≤ (k : ℝ) + (K₀ : ℝ) + 1
        linarith [Nat.cast_nonneg (α := ℝ) k])
      have hv0_sq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0.ne'
      have hmul : 4 * v 1 ≤ t k * v 0 ^ 2 := (div_le_iff₀ hv0_sq).mp htk_ge
      have hquad : t k * v 1 ≤ (t k * v 0 / 2) ^ 2 := by
        have : t k * v 1 * 4 ≤ t k * (t k * v 0 ^ 2) := by nlinarith
        linarith
      exact hquad.trans hsq
    · have hlim0 : Tendsto (fun k ↦ v 0 + (t k)⁻¹) atTop (𝓝 (v 0 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht_top)
      rw [add_zero] at hlim0
      have hlim := tendsto_toLp_fin2 (l := atTop) hlim0 (tendsto_const_nhds (x := v 1))
      have hv_eq : WithLp.toLp 2 ![v 0, v 1] = v := by ext j; fin_cases j <;> rfl
      rw [hv_eq] at hlim
      refine hlim.congr fun k ↦ ?_
      have hne : t k ≠ 0 := by positivity
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero]
        field_simp [hne]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, x, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        field_simp [hne]
  have hK_cone : asymptoticCone ℝ K = {v | 0 ≤ v 0 ∧ v 0 ≤ v 1} := by
    ext v
    constructor
    · intro hv
      rw [mem_asymptoticCone_iff_seq] at hv
      obtain ⟨t, x, ht_pos, ht_top, hxK, hx_tend⟩ := hv
      have h0 : Tendsto (fun k ↦ ((t k)⁻¹ • x k) 0) atTop (𝓝 (v 0)) :=
        (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hx_tend
      have h1 : Tendsto (fun k ↦ ((t k)⁻¹ • x k) 1) atTop (𝓝 (v 1)) :=
        (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hx_tend
      have hinv0 : Tendsto (fun k ↦ (t k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht_top
      have hv0 : 0 ≤ v 0 := ge_of_tendsto h0 (Eventually.of_forall fun k ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (ht_pos k)).le (by linarith [(hxK k).1]))
      have hv01 : v 0 ≤ v 1 := by
        have hdiff : Tendsto (fun k ↦ ((t k)⁻¹ • x k) 0 - (t k)⁻¹) atTop (𝓝 (v 0 - 0)) :=
          h0.sub hinv0
        rw [sub_zero] at hdiff
        exact le_of_tendsto_of_tendsto' hdiff h1 fun k ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul]
          have hle := mul_le_mul_of_nonneg_left (hxK k).2.1 (inv_pos.mpr (ht_pos k)).le
          linarith
      exact ⟨hv0, hv01⟩
    · rintro ⟨hv0, hv01⟩
      rcases lt_or_eq_of_le hv0 with hv0_pos | hv0_zero
      · exact hpos_dir v hv0_pos hv01
      · let w : ℕ → EuclideanSpace ℝ (Fin 2) :=
          fun m ↦ WithLp.toLp 2 ![((m : ℝ) + 1)⁻¹, v 1 + ((m : ℝ) + 1)⁻¹]
        have hw_mem : ∀ m : ℕ, w m ∈ asymptoticCone ℝ K := fun m ↦
          hpos_dir (w m) (by simp only [w, Matrix.cons_val_zero]; positivity)
            (by simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hv0_zero, hv01])
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim1 : Tendsto (fun m : ℕ ↦ v 1 + ((m : ℝ) + 1)⁻¹) atTop (𝓝 (v 1 + 0)) :=
          tendsto_const_nhds.add hinv
        rw [add_zero] at hlim1
        have hw_lim : Tendsto w atTop (𝓝 v) := by
          have hv_eq : WithLp.toLp 2 ![0, v 1] = v := by
            ext j; fin_cases j <;> simp [hv0_zero]
          simpa only [w, hv_eq] using tendsto_toLp_fin2 hinv hlim1
        exact isClosed_asymptoticCone.mem_of_tendsto hw_lim (Eventually.of_forall hw_mem)
  have hscalar : ∀ i : Fin 2,
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) = {0} := by
    intro i
    rw [hK_cone]
    ext v
    rw [mem_polyScalarSolSet_iff_forall_le, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hv0, hv01⟩, hmin⟩
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ v 0 ≤ v 1} := by simp
      have hle := hmin 0 h0_mem
      fin_cases i
      · simp only [Fin.zero_eta, ← vecRecessionPoly_apply, hrec0.2, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hle
        have hv1_zero : v 1 = 0 := le_antisymm (by
          by_contra hpos
          exact not_lt_of_ge hle (pow_pos (not_le.mp hpos) 3)) (hv0.trans hv01)
        have hv0_zero : v 0 = 0 := le_antisymm (hv1_zero ▸ hv01) hv0
        ext j; fin_cases j <;> simp [hv0_zero, hv1_zero]
      · simp only [Fin.mk_one, ← vecRecessionPoly_apply, hrec1.2, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hle
        have hv1_zero : v 1 = 0 := by nlinarith [hv0, hv01]
        have hv0_zero : v 0 = 0 := le_antisymm (hv1_zero ▸ hv01) hv0
        ext j; fin_cases j <;> simp [hv0_zero, hv1_zero]
    · rintro rfl
      refine ⟨by simp, fun y ⟨hy0, hy01⟩ ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, ← vecRecessionPoly_apply, hrec0.2, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact pow_nonneg (hy0.trans hy01) 3
      · simp only [Fin.mk_one, ← vecRecessionPoly_apply, hrec1.2, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg (y 1)
  have hKne : K.Nonempty := ⟨WithLp.toLp 2 ![1, 1], by
    simp only [K, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      Real.exp_zero]
    norm_num⟩
  have hdeg : ∀ i : Fin 2, 1 ≤ (f i).totalDegree := fun i ↦ by
    fin_cases i
    · simp [hrec0.1]
    · simp [hrec1.1]
  have hsol := nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar
    hKne hKcl hdeg hscalar
  exact ⟨hKcl, hK_not_conv, hf0_not_conv, hrec0.2, hrec1.2, hK_cone, hscalar, hsol.1, hsol.2⟩

/-- Concrete example showing that mixed scalar regularity (`SOL(K_∞, f₀^∞) = {0}` and
`SOL(K_∞, f₁^∞) = ∅`) can yield an unbounded Pareto solution set `SOL^s(K, f)`:
`f₁(x₁, x₂) = x₁³`, `f₂(x₁, x₂) = -x₁² + x₂` on `K = {(x₁, x₂) : 0 ≤ x₂ ≤ x₁}`. -/
theorem example_unbounded_paretoSolSet_of_mixed_scalar_regularity :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 3,
      -(MvPolynomial.X 0 ^ 2) + MvPolynomial.X 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 1 ∧ x 1 ≤ x 0}
    asymptoticCone ℝ K = K ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 3 ∧
      vecRecessionPoly f 1 = -(MvPolynomial.X 0 ^ 2) ∧
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 0)) = {0} ∧
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 1)) = ∅ ∧
      {x : EuclideanSpace ℝ (Fin 2) | x ∈ K ∧ 0 ≤ x 0 ∧ x 1 = 0} ⊆ paretoSolSet K f ∧
      ¬ Bornology.IsBounded (paretoSolSet K f) := by
  intro f K
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦ by
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]
  have hK_cone : asymptoticCone ℝ K = K := by
    refine asymptoticCone_eq_self_of_cone (by simp [K]) ?_ hKconv ?_
    · have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ x 0} := rfl
      rw [heq]
      exact (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous
          (EuclideanSpace.proj (0 : Fin 2)).continuous)
    · intro x hx v hv t ht
      refine ⟨add_nonneg hx.1 (mul_nonneg ht hv.1), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2, hv.2]
  have hrec0 : vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 3 := by
    refine (recessionPoly_eq_of_split (f 0) (MvPolynomial.X 0 ^ 3) 0 (by simp [f])
      (MvPolynomial.isHomogeneous_X_pow 0 3) ![1, 0] (by simp) (by simp)).2
  have hrec1 : vecRecessionPoly f 1 = -(MvPolynomial.X 0 ^ 2) := by
    refine (recessionPoly_eq_of_split (f 1) (-(MvPolynomial.X 0 ^ 2)) (MvPolynomial.X 1) rfl
      (MvPolynomial.isHomogeneous_X_pow 0 2).neg ![1, 0] (by simp) (by simp)).2
  have hsc0 : polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 0)) = {0} := by
    rw [hK_cone, ← vecRecessionPoly_apply, hrec0]
    ext x
    rw [mem_polyScalarSolSet_iff_forall_le, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxK, hmin⟩
      have hle := hmin 0 (by simp [K])
      simp only [map_pow, MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
      have hx0_zero : x 0 = 0 := le_antisymm (by
        by_contra hpos
        exact not_lt_of_ge hle (pow_pos (not_le.mp hpos) 3)) (hxK.1.trans hxK.2)
      have hx1_zero : x 1 = 0 := le_antisymm (hx0_zero ▸ hxK.2) hxK.1
      ext i; fin_cases i <;> simp [hx0_zero, hx1_zero]
    · rintro rfl
      refine ⟨by simp [K], fun y hy ↦ ?_⟩
      simp only [map_pow, MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact pow_nonneg (hy.1.trans hy.2) 3
  have hsc1 : polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 1)) = ∅ := by
    rw [hK_cone, ← vecRecessionPoly_apply, hrec1, Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_polyScalarSolSet_iff_forall_le] at hx
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0 + 1, 0]
    have hyK : y ∈ K := by
      simp only [K, Set.mem_ofPred_eq, y, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨le_rfl, by linarith [hx.1.1, hx.1.2]⟩
    have hle := hx.2 y hyK
    simp only [map_neg, map_pow, MvPolynomial.eval_X, y, Matrix.cons_val_zero] at hle
    nlinarith [hx.1.1, hx.1.2]
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | x ∈ K ∧ 0 ≤ x 0 ∧ x 1 = 0} ⊆ paretoSolSet K f := by
    rintro xStar ⟨hxStarK, hx0, hx1⟩
    rw [mem_paretoSolSet_iff]
    refine ⟨hxStarK, fun x hxK ⟨hle, _, hlt⟩ ↦ ?_⟩
    have hle0 := hle 0
    have hle1 := hle 1
    simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
      map_neg, map_pow, MvPolynomial.eval_X, hx1, add_zero] at hle0 hle1
    have hx_le : x 0 ≤ xStar 0 :=
      (pow_le_pow_iff_left₀ (hxK.1.trans hxK.2) hx0 (by norm_num : 3 ≠ 0)).mp hle0
    have hx_eq0 : x 0 = xStar 0 := by nlinarith [hxK.1, hxK.2, hx0]
    have hx_eq1 : x 1 = 0 := by nlinarith [hxK.1, hx_eq0]
    have heq : x = xStar := by
      ext j; fin_cases j <;> simp [hx1, hx_eq0, hx_eq1]
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hnb : ¬ Bornology.IsBounded (paretoSolSet K f) :=
    not_isBounded_of_seq (0 : Fin 2) (fun t ↦ WithLp.toLp 2 ![t, 0])
      (fun t ht ↦ hsub ⟨⟨le_rfl, ht⟩, ht, rfl⟩) (fun t ht ↦ by simp [abs_of_nonneg ht])
  exact ⟨hK_cone, hrec0, hrec1, hsc0, hsc1, hsub, hnb⟩

/-- **Frank–Wolfe-type existence and compactness theorem (strong regularity)**: if `s ≥ 1`, `K`
is nonempty and closed, every component of `f` has degree at least `1`, `PVOP(K, f)` is strongly
regular, and `f` is bounded from below on `K`, then `SOL^s(K, f)` is nonempty and `SOL^w(K, f)` is
compact. -/
theorem nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_isStronglyRegular {n s : ℕ}
    [NeZero s] {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hreg : IsStronglyRegular K f) (hbdd : IsVecBoundedBelowOn K (evalVecPoly f)) :
    (paretoSolSet K f).Nonempty ∧ IsCompact (weakParetoSolSet K f) :=
  nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_of_forall_scalar hKne hKcl hdeg
    ((isStronglyRegular_and_isVecBoundedBelowOn_iff hKne hKcl hdeg).mp ⟨hreg, hbdd⟩)

/-- Concrete example showing that the converse of strong-regularity existence/compactness
criteria fails in general: `f(x₁, x₂) = (x₁ x₂ + 1, x₁ x₂ + x₁ - 1)` on
`K = {(x₁, x₂) : 1 ≤ x₁, 1 ≤ x₂}` has `SOL^s(K, f) = SOL^w(K, f) = {(1, 1)}`, while both
`SOL(K_∞, f_i^∞)` are unbounded and `PVOP(K, f)` is not strongly regular. -/
theorem example_converse_existt_fails :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 1,
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 - MvPolynomial.C 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0 ∧ 1 ≤ x 1}
    asymptoticCone ℝ K = {v | 0 ≤ v 0 ∧ 0 ≤ v 1} ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      vecRecessionPoly f 1 = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      paretoSolSet K f = {WithLp.toLp 2 ![1, 1]} ∧
      weakParetoSolSet K f = {WithLp.toLp 2 ![1, 1]} ∧
      ¬ Bornology.IsBounded
        (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 0))) ∧
      ¬ Bornology.IsBounded
        (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 1))) ∧
      ¬ IsStronglyRegular K f := by
  intro f K
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx₁K : x₁ ∈ K := by simp [K, x₁]
  have hKcl : IsClosed K := by
    have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 1} := rfl
    rw [heq]
    exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hK_cone : asymptoticCone ℝ K = {v | 0 ≤ v 0 ∧ 0 ≤ v 1} := by
    rw [(asymptoticCone_eq_recessionCone_of_convex ⟨x₁, hx₁K⟩ hKcl hKconv).2]
    ext v
    simp only [SetLike.mem_coe, Set.mem_recessionCone, Set.mem_ofPred_eq]
    constructor
    · intro hv
      have hmem := hv x₁ hx₁K 1 zero_le_one
      simp only [K, Set.mem_ofPred_eq, PiLp.add_apply, one_smul, x₁, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hmem
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hv0, hv1⟩ x hx t ht
      refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        nlinarith [hx.1, hx.2]
  have hrec0 : vecRecessionPoly f 0 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    refine (recessionPoly_eq_of_split (f 0) (MvPolynomial.X 0 * MvPolynomial.X 1) (MvPolynomial.C 1)
      rfl ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1))
      ![1, 1] (by simp) (by simp)).2
  have hrec1 : vecRecessionPoly f 1 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    refine (recessionPoly_eq_of_split (f 1) (MvPolynomial.X 0 * MvPolynomial.X 1)
      (MvPolynomial.X 0 - MvPolynomial.C 1) ?_
      ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1))
      ![1, 1] (by simp) ?_).2
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle := (totalDegree_sub_le_max _ _).trans (max_le h1 h2)
      omega
  have hstrict : ∀ x ∈ K, x ≠ x₁ → ∀ i : Fin 2, evalVecPoly f x₁ i < evalVecPoly f x i := by
    intro x hxK hxne i
    have hx_gt : 1 < x 0 * x 1 := by
      by_contra hle
      push Not at hle
      have hx0_eq : x 0 = 1 := le_antisymm (by nlinarith [hxK.1, hxK.2]) hxK.1
      have hx1_eq : x 1 = 1 := le_antisymm (by nlinarith [hxK.1, hxK.2]) hxK.2
      exact hxne (by ext j; fin_cases j <;> simp [x₁, hx0_eq, hx1_eq])
    fin_cases i
    · simp only [Fin.zero_eta, evalVecPoly_apply, f, Matrix.cons_val_zero, map_add, map_mul,
        MvPolynomial.eval_X, MvPolynomial.eval_C, x₁, Matrix.cons_val_one]
      linarith
    · simp only [Fin.mk_one, evalVecPoly_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, x₁]
      linarith [hxK.1]
  have hpareto : paretoSolSet K f = {x₁} := by
    ext x
    rw [mem_paretoSolSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_contra hxne
      exact hnot x₁ hx₁K
        ⟨fun i ↦ (hstrict x hxK hxne i).le, 0, hstrict x hxK hxne 0⟩
    · rintro rfl
      refine ⟨hx₁K, fun y hyK ⟨hle, i, hlt⟩ ↦ ?_⟩
      by_cases hyne : y = x₁
      · rw [hyne] at hlt
        exact lt_irrefl _ hlt
      · exact not_lt_of_ge (hle i) (hstrict y hyK hyne i)
  have hweak : weakParetoSolSet K f = {x₁} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (hpareto ▸ paretoSolSet_subset_weakParetoSolSet K f)
    rw [mem_weakParetoSolSet_iff] at hx
    rw [Set.mem_singleton_iff]
    by_contra hxne
    obtain ⟨i, hi⟩ := hx.2 x₁ hx₁K
    exact not_lt_of_ge hi (hstrict x hx.1 hxne i)
  have hnb_sc0 : ¬ Bornology.IsBounded
      (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 0))) := by
    refine not_isBounded_of_seq (0 : Fin 2) (fun t ↦ WithLp.toLp 2 ![t, 0])
      (fun t ht ↦ ?_) (fun t ht ↦ by simp [abs_of_nonneg ht])
    rw [hK_cone, mem_polyScalarSolSet_iff_forall_le, ← vecRecessionPoly_apply, hrec0]
    refine ⟨⟨ht, le_rfl⟩, fun y ⟨hy0, hy1⟩ ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    exact mul_nonneg hy0 hy1
  have hnb_sc1 : ¬ Bornology.IsBounded
      (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 1))) := by
    refine not_isBounded_of_seq (0 : Fin 2) (fun t ↦ WithLp.toLp 2 ![t, 0])
      (fun t ht ↦ ?_) (fun t ht ↦ by simp [abs_of_nonneg ht])
    rw [hK_cone, mem_polyScalarSolSet_iff_forall_le, ← vecRecessionPoly_apply, hrec1]
    refine ⟨⟨ht, le_rfl⟩, fun y ⟨hy0, hy1⟩ ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    exact mul_nonneg hy0 hy1
  have hnot_sreg : ¬ IsStronglyRegular K f := by
    intro hsreg
    rw [isStronglyRegular_iff] at hsreg
    have hsub := polyScalarSolSet_subset_weakParetoSolSet (asymptoticCone ℝ K)
      (vecRecessionPoly f) 0
    rw [vecRecessionPoly_apply] at hsub
    exact hnb_sc0 (hsreg.subset hsub)
  exact ⟨hK_cone, hrec0, hrec1, hpareto, hweak, hnb_sc0, hnb_sc1, hnot_sreg⟩

/-- Stability of emptiness of `SOL^w(K, f)` under strictly lower-degree perturbations: if `K` is
nonempty, every component of `f` has degree at least `1`, `deg g_i < deg f_i` for every `i`, and
`SOL^w(K_∞, f^∞) = ∅`, then `SOL^w(K, f + g) = ∅`. -/
theorem weakParetoSolSet_add_eq_empty_of_eq_empty {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hgdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅) :
    weakParetoSolSet K (f + g) = ∅ := by
  obtain ⟨hdeg_add, hrec_eq⟩ := totalDegree_and_vecRecessionPoly_add_of_lt hdeg hgdeg
  exact weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty hKne hdeg_add (hrec_eq ▸ hempty)

/-- Stability of nonemptiness of `SOL^s(K, f)` and compactness of `SOL^w(K, f)` under strictly
lower-degree perturbations: if `s ≥ 1`, `K` is nonempty and closed, every component of `f` has
degree at least `1`, `deg g_i < deg f_i` for every `i`, and `SOL^w(K_∞, f^∞) = {0}`, then
`SOL^s(K, f + g)` is nonempty and `SOL^w(K, f + g)` is compact. -/
theorem nonempty_paretoSolSet_and_isCompact_weakParetoSolSet_add {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hgdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hweak : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    (paretoSolSet K (f + g)).Nonempty ∧ IsCompact (weakParetoSolSet K (f + g)) := by
  obtain ⟨hdeg_add, hrec_eq⟩ := totalDegree_and_vecRecessionPoly_add_of_lt hdeg hgdeg
  exact nonempty_paretoSolSet_and_isCompact_weakParetoSolSet hKne hKcl hdeg_add
    (hrec_eq ▸ hweak)

end StrongRegularityCase

end Papers.arxiv_2101_03739
