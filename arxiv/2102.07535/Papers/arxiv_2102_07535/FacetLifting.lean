module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Papers.arxiv_2102_07535.Symmetry
public import Papers.arxiv_2102_07535.FullDim
public import Papers.arxiv_2102_07535.Polyhedrality
public import Papers.arxiv_2102_07535.Contraction
public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import Mathlib.Data.Matrix.Mul

import TauCeti.Geometry.Convex.Cone.Face.Exposed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Lifting of Valid Inequalities and Facets of the Holographic Entropy Cone

Formalization of Section 4.2 (L1610–1808) of Avis and Hernández-Cuenca (2021),
*On the foundations and extremal structure of the holographic entropy cone* (`arXiv:2102.07535`),
under standard Lean axioms:
- Valid inequalities `IsValidIneq`, facet inequalities `IsFacetIneq`, and root characterization.
- Terminal support `ineqTermSupport`, general zero-lifting `zeroLiftIneq`, and trivial
  zero-lifting `trivialZeroLiftIneq`.
- Proposition 6 (`ineqlift`): `zeroLiftIneq_valid` and `mmi_valid_general` (`eq:mmig`).
- Balanced inequalities `IsBalanced`, `starBalanceMatrix` ($D^n$), and Lemma 3 (`lem:starbal`).
- Proposition 7 (`prop:facetlift`): `trivialZeroLiftIneq_isFacetIneq`.
- Proposition 8 (`prop:sal`): `isFacetIneq_singletonSA`, `isFacetIneq_saIneqVec_iff`, and
  `isFacetIneq_extSymAction_saIneqVec_iff`.
- Superbalanced inequalities `IsSuperbalanced`, `qTilde` (`eq:qtilde`), `qTilde_swap_last`
  (`eq:sbsim`), Lemma 4 (`lem:sb`), and the empty-set remark on 3-party MMI.
- Theorem 5 (`thm:facet`): canonical-form projection, simple zero-lift `dupBlock`, and
  `zeroLiftIneq_isSuperbalanced_facet`.
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators Matrix

private lemma last_notMem_liftTermSet {n : ℕ} (I : TermSet n) :
    Fin.last n ∉ (liftTermSet I).1 := by
  simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  exact fun i _ ↦ Fin.castSucc_ne_last i

private lemma castSucc_eq_of_ne_last {n : ℕ} {x : Fin (n + 1)} (hx : x ≠ Fin.last n) :
    ∃ j : Fin n, x = j.castSucc :=
  ⟨⟨x.1, by have := x.2; have : x.1 ≠ n := fun h ↦ hx (Fin.ext h); omega⟩, Fin.ext rfl⟩

/-! ### 1. Valid inequalities, facets, and general zero-lifting (`ineqlift`) -/

/-- An inequality $q \cdot S \ge 0$ is valid for $H_n$ if $\langle q, S \rangle \ge 0$ for all
$S \in H_n$. -/
def IsValidIneq {n : ℕ} (q : SVec n) : Prop := ∀ S ∈ hecCone n, 0 ≤ dotDual q S

/-- Definitional unfolding of `IsValidIneq`. -/
theorem isValidIneq_def {n : ℕ} (q : SVec n) :
    IsValidIneq q = (∀ S ∈ hecCone n, 0 ≤ dotDual q S) := by rfl

/-- Characterization of `IsValidIneq`. -/
theorem isValidIneq_iff {n : ℕ} (q : SVec n) :
    IsValidIneq q ↔ ∀ S ∈ hecCone n, 0 ≤ dotDual q S := by rfl

/-- The zero vector defines a valid inequality on $H_n$. -/
theorem isValidIneq_zero (n : ℕ) : IsValidIneq (0 : SVec n) := fun _ _ ↦ by simp

private lemma dotDual_add {n : ℕ} (q₁ q₂ S : SVec n) :
    dotDual (q₁ + q₂) S = dotDual q₁ S + dotDual q₂ S := by
  simp [dotDual_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dotDual_sub {n : ℕ} (q₁ q₂ S : SVec n) :
    dotDual (q₁ - q₂) S = dotDual q₁ S - dotDual q₂ S := by
  simp [dotDual_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dotDual_single_one {n : ℕ} (I : TermSet n) (S : SVec n) :
    dotDual (Pi.single I (1 : ℝ)) S = S I := by classical simp [dotDual_apply, Pi.single_apply]

/-- Sum of two valid inequalities is valid. -/
theorem isValidIneq_add {n : ℕ} {q₁ q₂ : SVec n} (h₁ : IsValidIneq q₁) (h₂ : IsValidIneq q₂) :
    IsValidIneq (q₁ + q₂) := fun S hS ↦ by rw [dotDual_add]; exact add_nonneg (h₁ S hS) (h₂ S hS)

/-- A vector $q \in \mathbb{R}^{2^n - 1}$ defines a facet inequality of $H_n$ if $q \cdot S \ge 0$
is valid for $H_n$ and $H_n \cap \ker(\langle q, \cdot \rangle)$ is a facet of $H_n$. -/
def IsFacetIneq {n : ℕ} (q : SVec n) : Prop :=
  IsValidIneq q ∧
    (hecCone n).IsFacetOf (hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q)))

/-- Definitional unfolding of `IsFacetIneq`. -/
theorem isFacetIneq_def {n : ℕ} (q : SVec n) :
    IsFacetIneq q = (IsValidIneq q ∧ (hecCone n).IsFacetOf
      (hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q)))) := by rfl

/-- Characterization of `IsFacetIneq`. -/
theorem isFacetIneq_iff {n : ℕ} (q : SVec n) :
    IsFacetIneq q ↔ IsValidIneq q ∧ (hecCone n).IsFacetOf
      (hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q))) := by rfl

/-- A facet inequality is valid. -/
theorem IsFacetIneq.isValidIneq {n : ℕ} {q : SVec n} (h : IsFacetIneq q) : IsValidIneq q := h.1

/-- The exposed face defined by a facet inequality is a facet of $H_n$. -/
theorem IsFacetIneq.isFacetOf {n : ℕ} {q : SVec n} (h : IsFacetIneq q) :
    (hecCone n).IsFacetOf (hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q))) := h.2

/-- Any facet inequality is nonzero. -/
theorem IsFacetIneq.ne_zero {n : ℕ} {q : SVec n} (h : IsFacetIneq q) : q ≠ 0 := fun h0 ↦
  h.2.ne (le_antisymm inf_le_left fun _ hS ↦ ⟨hS, by simp [h0]⟩)

private lemma finrank_ker_dual_of_ne_zero {n : ℕ} {ψ : Module.Dual ℝ (SVec n)} (hψ : ψ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker ψ) = 2 ^ n - 2 := by
  obtain ⟨S, hS⟩ : ∃ S : SVec n, ψ S ≠ 0 := by
    by_contra h; push Not at h; exact hψ (LinearMap.ext h)
  have hsurj : LinearMap.range ψ = ⊤ := Submodule.eq_top_iff'.mpr fun c ↦
    ⟨(c / ψ S) • S, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hS]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at hrk
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    card_termSet] at hrk; omega

/-- Root characterization (sufficiency): if $q \ne 0$ is valid on $H_n$ and admits $2^n - 2$
linearly independent roots in $H_n$, then $q$ defines a facet of $H_n$. -/
theorem isFacetIneq_of_linIndep_roots {n : ℕ} {q : SVec n} (hq_valid : IsValidIneq q)
    (hq_ne : q ≠ 0) (r : Fin (2 ^ n - 2) → SVec n) (hr_lin : LinearIndependent ℝ r)
    (hr_mem : ∀ k, r k ∈ hecCone n) (hr_root : ∀ k, dotDual q (r k) = 0) : IsFacetIneq q := by
  have hqdual : dotDual q ≠ 0 :=
    fun h ↦ hq_ne (dotDual_injective (h.trans (LinearMap.ext fun _ ↦ by simp)))
  refine ⟨hq_valid, PointedCone.isFaceOf_inf_ker hq_valid, fun heq ↦ ?_, fun F hF hτF ↦ ?_⟩
  · have hle : ⊤ ≤ LinearMap.ker (dotDual q) := hecCone_linearSpan_eq_top n ▸
      Submodule.span_le.mpr fun S hS ↦ (heq.symm ▸ hS).2
    exact hqdual (LinearMap.ker_eq_top.mp (top_le_iff.mp hle))
  · by_cases hFC : F = hecCone n; · exact Or.inr hFC
    left; obtain ⟨ψ, _, hψ_eq⟩ := hF.exists_nonneg_linear_inf_ker (hecCone_fg n)
    have hψ_ne : ψ ≠ 0 := fun h0 ↦
      hFC (by rw [← hψ_eq]; exact le_antisymm inf_le_left fun S hS ↦ ⟨hS, by simp [h0]⟩)
    let R := Submodule.span ℝ (Set.range r)
    have hF_ker : F.linearSpan ≤ LinearMap.ker ψ :=
      Submodule.span_le.mpr fun S hS ↦ (hψ_eq.symm ▸ hS).2
    have hR_kerψ : R = LinearMap.ker ψ := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
        PointedCone.mem_linearSpan_of_mem (hτF ⟨hr_mem k, hr_root k⟩))).trans hF_ker)
      (by rw [finrank_span_eq_card hr_lin, Fintype.card_fin, finrank_ker_dual_of_ne_zero hψ_ne])
    have hR_kerq : R = LinearMap.ker (dotDual q) := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hr_root))
      (by rw [finrank_span_eq_card hr_lin, Fintype.card_fin, finrank_ker_dual_of_ne_zero hqdual])
    exact le_antisymm (fun S hSF ↦ ⟨hF.le hSF, by
      rw [← hR_kerq, hR_kerψ]; exact hF_ker (PointedCone.mem_linearSpan_of_mem hSF)⟩) hτF

/-- Full characterization of facets of $H_n$: $q$ defines a facet iff $q$ is valid, $q \ne 0$,
and there exist $2^n - 2$ linearly independent roots of $q$ in $H_n$. -/
theorem isFacetIneq_iff_exists_linIndep_roots {n : ℕ} (q : SVec n) :
    IsFacetIneq q ↔ IsValidIneq q ∧ q ≠ 0 ∧ ∃ r : Fin (2 ^ n - 2) → SVec n,
      LinearIndependent ℝ r ∧ (∀ k, r k ∈ hecCone n) ∧ (∀ k, dotDual q (r k) = 0) := by
  classical
  refine ⟨fun hf ↦ ?_, fun ⟨hv, hne, r, hlin, hmem, hroot⟩ ↦
    isFacetIneq_of_linIndep_roots hv hne r hlin hmem hroot⟩
  let τ := hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q))
  have hτ_rk : Module.finrank ℝ τ.linearSpan = 2 ^ n - 2 := by
    have h1 : Module.finrank ℝ τ.linearSpan + 1 = Module.finrank ℝ (hecCone n).linearSpan :=
      hf.2.finrank_linearSpan_add_one_eq (hecCone_fg n)
    rw [finrank_hecCone_linearSpan n] at h1; omega
  obtain ⟨b, hb_sub, hb_span, hb_lin⟩ := exists_linearIndependent ℝ (τ : Set (SVec n))
  have : Fintype b := @Fintype.ofFinite _ (Module.Finite.finite_basis (Module.Basis.span hb_lin))
  have hb_card : Fintype.card b = 2 ^ n - 2 := by
    have h1 := finrank_span_eq_card hb_lin; rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      hb_span, ← PointedCone.linearSpan_def, hτ_rk] at h1; exact h1.symm
  let e := (Fintype.equivFinOfCardEq hb_card).symm
  exact ⟨hf.1, hf.ne_zero, fun k ↦ (e k).1, hb_lin.comp e e.injective,
    fun k ↦ (hb_sub (e k).2).1, fun k ↦ (hb_sub (e k).2).2⟩

/-- Terminal support $K \subseteq [n]$ of an inequality vector $q \in \mathbb{R}^{2^n - 1}$. -/
noncomputable def ineqTermSupport {n : ℕ} (q : SVec n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ ∃ I : TermSet n, i ∈ I.1 ∧ q I ≠ 0

/-- Membership characterization for `ineqTermSupport`. -/
@[simp] theorem mem_ineqTermSupport {n : ℕ} (q : SVec n) (i : Fin n) :
    i ∈ ineqTermSupport q ↔ ∃ I : TermSet n, i ∈ I.1 ∧ q I ≠ 0 := by
  classical simp [ineqTermSupport]

/-- Any subset $I$ with $q_I \ne 0$ is contained in `ineqTermSupport q`. -/
theorem subset_ineqTermSupport_of_ne_zero {n : ℕ} {q : SVec n} {I : TermSet n} (hI : q I ≠ 0) :
    I.1 ⊆ ineqTermSupport q := fun i hi ↦ (mem_ineqTermSupport q i).mpr ⟨I, hi, hI⟩

private lemma eq_zero_of_not_subset_ineqTermSupport {n : ℕ} {q : SVec n} {I : TermSet n}
    (h : ¬ I.1 ⊆ ineqTermSupport q) : q I = 0 := by
  by_contra hnz; exact h (subset_ineqTermSupport_of_ne_zero hnz)

/-- Replacement of each singleton $i \in I$ by its block `blocks i ⊆ Fin m`. -/
def liftBlocksTermSet {n m : ℕ} (blocks : Fin n → Finset (Fin m)) (I : TermSet n) :
    Finset (Fin m) := I.1.biUnion blocks

/-- Definitional unfolding of `liftBlocksTermSet`. -/
theorem liftBlocksTermSet_def {n m : ℕ} (blocks : Fin n → Finset (Fin m)) (I : TermSet n) :
    liftBlocksTermSet blocks I = I.1.biUnion blocks := by rfl

private lemma liftBlocksTermSet_nonempty_of_subset {n m : ℕ} {K : Finset (Fin n)}
    {blocks : Fin n → Finset (Fin m)} (hne : ∀ i ∈ K, (blocks i).Nonempty)
    {I : TermSet n} (hsub : I.1 ⊆ K) : (liftBlocksTermSet blocks I).Nonempty :=
  let ⟨i, hi⟩ := I.2; let ⟨x, hx⟩ := hne i (hsub hi); ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩

/-- When `blocks` are nonempty on `ineqTermSupport q` and `I ⊆ ineqTermSupport q` is nonempty,
`liftBlocksTermSet blocks I` is nonempty. -/
theorem liftBlocksTermSet_nonempty {n m : ℕ} {q : SVec n} {blocks : Fin n → Finset (Fin m)}
    (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty) {I : TermSet n}
    (hsub : I.1 ⊆ ineqTermSupport q) : (liftBlocksTermSet blocks I).Nonempty :=
  liftBlocksTermSet_nonempty_of_subset hne hsub

/-- General zero-lift of $q \in \mathbb{R}^{2^n - 1}$ along `blocks : Fin n → Finset (Fin m)`. -/
noncomputable def zeroLiftIneq {n m : ℕ} (q : SVec n) (blocks : Fin n → Finset (Fin m)) :
    SVec m := by
  classical exact fun J ↦ ∑ I : TermSet n,
    if I.1 ⊆ ineqTermSupport q ∧ liftBlocksTermSet blocks I = J.1 then q I else 0

/-- Evaluation formula for `zeroLiftIneq`. -/
theorem zeroLiftIneq_apply {n m : ℕ} (q : SVec n) (blocks : Fin n → Finset (Fin m))
    (J : TermSet m) :
    zeroLiftIneq q blocks J = ∑ I : TermSet n,
      if I.1 ⊆ ineqTermSupport q ∧ liftBlocksTermSet blocks I = J.1 then q I else 0 := by
  classical rfl

/-- Pairing formula for `zeroLiftIneq`: $\langle q', S' \rangle =
\sum_{I \subseteq K} q_I S'_{I'}$. -/
theorem dotDual_zeroLiftIneq {n m : ℕ} {q : SVec n} (blocks : Fin n → Finset (Fin m))
    (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty) (S' : SVec m) :
    dotDual (zeroLiftIneq q blocks) S' = ∑ I : TermSet n,
      if h : I.1 ⊆ ineqTermSupport q then
        q I * S' ⟨liftBlocksTermSet blocks I, liftBlocksTermSet_nonempty hne h⟩ else 0 := by
  classical
  simp only [dotDual_apply, zeroLiftIneq_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hsub : I.1 ⊆ ineqTermSupport q
  · simp only [hsub, true_and, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨liftBlocksTermSet blocks I, liftBlocksTermSet_nonempty hne hsub⟩
      (fun J _ hneJ ↦ by simp [show liftBlocksTermSet blocks I ≠ J.1 from
        fun h ↦ hneJ (Subtype.ext h.symm)]) (by simp)]; simp
  · simp [hsub]

private lemma dotDual_zeroLiftIneq_of_eq {n m : ℕ} {q : SVec n}
    {blocks : Fin n → Finset (Fin m)} (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty)
    (f : TermSet n → TermSet m)
    (hf : ∀ I, I.1 ⊆ ineqTermSupport q → liftBlocksTermSet blocks I = (f I).1) (S' : SVec m) :
    dotDual (zeroLiftIneq q blocks) S' = ∑ I : TermSet n, q I * S' (f I) := by
  rw [dotDual_zeroLiftIneq blocks hne S']; refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : I.1 ⊆ ineqTermSupport q
  · simp only [hI, ↓reduceDIte]; exact congrArg (q I * S' ·) (Subtype.ext (hf I hI))
  · simp [hI, eq_zero_of_not_subset_ineqTermSupport hI]

/-- Trivial zero-lift of $q \in \mathbb{R}^{2^n - 1}$ to $\mathbb{R}^{2^{n+1} - 1}$. -/
def trivialZeroLiftIneq {n : ℕ} (q : SVec n) : SVec (n + 1) :=
  fun J ↦ if h : Fin.last n ∉ J.1 ∧ (dropLastFinset J.1).Nonempty then
    q ⟨dropLastFinset J.1, h.2⟩ else 0

/-- Definitional evaluation formula for `trivialZeroLiftIneq`. -/
theorem trivialZeroLiftIneq_apply {n : ℕ} (q : SVec n) (J : TermSet (n + 1)) :
    trivialZeroLiftIneq q J = if h : Fin.last n ∉ J.1 ∧ (dropLastFinset J.1).Nonempty then
      q ⟨dropLastFinset J.1, h.2⟩ else 0 := by rfl

/-- `trivialZeroLiftIneq q` agrees with `q` on subsets $I \subseteq [n]$. -/
@[simp] theorem trivialZeroLiftIneq_liftTermSet {n : ℕ} (q : SVec n) (I : TermSet n) :
    trivialZeroLiftIneq q (liftTermSet I) = q I := by
  rw [trivialZeroLiftIneq_apply]
  have hdrop : dropLastFinset (liftTermSet I).1 = I.1 := by ext i; simp [liftTermSet_val]
  simp only [last_notMem_liftTermSet, not_false_eq_true, hdrop.symm ▸ I.2, and_self, ↓reduceDIte]
  exact congrArg q (Subtype.ext hdrop)

/-- `trivialZeroLiftIneq q` vanishes on any subset containing `Fin.last n`. -/
@[simp] theorem trivialZeroLiftIneq_eq_zero_of_last_mem {n : ℕ} (q : SVec n)
    {J : TermSet (n + 1)} (hJ : Fin.last n ∈ J.1) : trivialZeroLiftIneq q J = 0 := by
  rw [trivialZeroLiftIneq_apply]; simp [hJ]

private lemma sum_termSetSucc_eq_of_last {n : ℕ} (f : TermSet (n + 1) → ℝ)
    (hf : ∀ J : TermSet (n + 1), Fin.last n ∈ J.1 → f J = 0) :
    (∑ J : TermSet (n + 1), f J) = ∑ I : TermSet n, f (liftTermSet I) := by
  rw [← (termSetSuccEquiv n).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), show (default : Unit) = () from rfl]
  simp only [termSetSuccEquiv_inl, termSetSuccEquiv_inr_inl, termSetSuccEquiv_inr_inr]
  rw [hf _ (Finset.mem_singleton_self _), add_zero]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun _ _ ↦ hf _ (Finset.mem_insert_self _ _))

/-- Dual pairing with `trivialZeroLiftIneq q` equals dual pairing of `q` with `projSVec S'`. -/
theorem dotDual_trivialZeroLiftIneq {n : ℕ} (q : SVec n) (S' : SVec (n + 1)) :
    dotDual (trivialZeroLiftIneq q) S' = dotDual q (projSVec S') := by
  rw [dotDual_apply, sum_termSetSucc_eq_of_last _ fun J hJ ↦ by simp [hJ]]; simp [dotDual_apply]

/-- `trivialZeroLiftIneq q` coincides with `zeroLiftIneq q (fun i ↦ {i.castSucc})`. -/
theorem trivialZeroLiftIneq_eq_zeroLiftIneq {n : ℕ} (q : SVec n) :
    trivialZeroLiftIneq q = zeroLiftIneq q (fun i ↦ {i.castSucc}) :=
  dotDual_injective <| LinearMap.ext fun S' ↦ by
    rw [dotDual_trivialZeroLiftIneq, dotDual_zeroLiftIneq_of_eq (fun _ _ ↦
      Finset.singleton_nonempty _) liftTermSet (fun I _ ↦ by
        ext y; simp [liftBlocksTermSet_def, liftTermSet_val, eq_comm]), dotDual_apply]
    simp only [projSVec_apply]

private lemma minCutWeight_contractWeight_eq {n N m M : ℕ} (hn : n < N) (hm : m < M)
    (g : Fin M → Fin N) (w : Weight M) (I : TermSet n) (J : TermSet m)
    (h_pull : ∀ W', IsCutFor hn I W' → IsCutFor hm J (Finset.univ.filter fun v ↦ g v ∈ W'))
    (h_push : ∀ W₀, IsCutFor hm J W₀ →
      ∃ W', IsCutFor hn I W' ∧ (Finset.univ.filter fun v ↦ g v ∈ W') = W₀) :
    minCutWeight hn (contractWeight g w) I = minCutWeight hm w J := by
  refine le_antisymm ?_ ((le_minCutWeight_iff _ _ _ _).mpr fun W' hW' ↦ by
    rw [cutWeight_contractWeight g w]; exact minCutWeight_le hm w (h_pull W' hW'))
  obtain ⟨W₀, hW₀, hWeq⟩ := exists_cut_eq_minCutWeight hm w J
  obtain ⟨W', hW', hpull⟩ := h_push W₀ hW₀
  exact (minCutWeight_le hn _ hW').trans (by rw [cutWeight_contractWeight g w, hpull, hWeq])

private lemma zeroLift_graph_realization {n m : ℕ} (K : Finset (Fin n))
    (blocks : Fin n → Finset (Fin m)) (hne : ∀ i ∈ K, (blocks i).Nonempty)
    (hdisj : Set.Pairwise (K : Set (Fin n)) fun i j ↦ Disjoint (blocks i) (blocks j))
    {S' : SVec m} (hS' : S' ∈ hecCone m) :
    ∃ S ∈ hecCone n, ∀ (I : TermSet n) (hI : I.1 ⊆ K),
      S I = S' ⟨liftBlocksTermSet blocks I, liftBlocksTermSet_nonempty_of_subset hne hI⟩ := by
  classical
  obtain ⟨N, hmN, hR⟩ := mem_hecCone_iff.mp hS'
  obtain ⟨w, hw, rfl⟩ := (isRealizableIn_iff hmN S').mp hR
  let N' := n + N + 1; have hnN' : n < N' := by omega
  let g : Fin N → Fin N' := fun v ↦ if hv : v.1 < m then
      if hex : ∃ i ∈ K, (⟨v.1, hv⟩ : Fin m) ∈ blocks i then termVert hnN' hex.choose
      else sinkVert (by omega)
    else if v.1 = N - 1 then sinkVert (by omega) else ⟨n + v.1, by omega⟩
  have hsink {u : Fin N} (hu : u.1 = N - 1) : u = sinkVert (by omega) := by ext; simp [hu]
  have hterm {u : Fin N} (hu : u.1 < m) : u = termVert hmN ⟨u.1, hu⟩ := Fin.ext (by simp)
  have hg_sink : g (sinkVert (by omega)) = sinkVert (by omega) := by
    dsimp only [g]; rw [dite_eq_right_iff.mpr fun h ↦ by simp at h; omega,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (by simp))]
  have hg_bulk {u} (h1 : ¬ u.1 < m) (h2 : u.1 ≠ N - 1) : (g u).1 = n + u.1 := by
    dsimp only [g]; simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  have hg_mem {i : Fin n} {j : Fin m} (hiK : i ∈ K) (hj : j ∈ blocks i) :
      g (termVert hmN j) = termVert hnN' i := by
    have hjlt : (termVert hmN j).1 < m := by simp [j.2]
    have hjeq : (⟨(termVert hmN j).1, hjlt⟩ : Fin m) = j := Fin.ext (termVert_val hmN j)
    have hex : ∃ i' ∈ K, (⟨_, hjlt⟩ : Fin m) ∈ blocks i' := ⟨i, hiK, hjeq.symm ▸ hj⟩
    dsimp only [g]; simp only [hjlt, hex, ↓reduceDIte]; congr 1; by_contra hne_i
    exact Finset.disjoint_left.mp (hdisj hex.choose_spec.1 hiK hne_i)
      hex.choose_spec.2 (hjeq.symm ▸ hj)
  have hg_nmem {j : Fin m} (hj : ∀ i ∈ K, j ∉ blocks i) :
      g (termVert hmN j) = sinkVert (by omega) := by
    have hjlt : (termVert hmN j).1 < m := by simp [j.2]
    dsimp only [g]; simp only [hjlt, show ¬ ∃ i ∈ K, (⟨_, hjlt⟩ : Fin m) ∈ blocks i from
      fun ⟨i, hK, hm⟩ ↦ hj i hK ((Fin.ext (termVert_val hmN j) : (⟨_, hjlt⟩ : Fin m) = j) ▸ hm),
      ↓reduceDIte]
  refine ⟨sVecOfWeight hnN' (contractWeight g w), mem_hecCone_iff.mpr ⟨N', hnN',
    (isRealizableIn_iff hnN' _).mpr ⟨contractWeight g w, contractWeight_nonneg g hw, rfl⟩⟩,
    fun I hI ↦ ?_⟩; simp only [sVecOfWeight_apply]
  refine minCutWeight_contractWeight_eq hnN' hmN g w I
    ⟨liftBlocksTermSet blocks I, liftBlocksTermSet_nonempty_of_subset hne hI⟩
    (fun W' hW' ↦ ⟨by simp [hg_sink, hW'.1], fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hex : ∃ i ∈ K, j ∈ blocks i
      · obtain ⟨i, hiK, hj⟩ := hex; rw [hg_mem hiK hj, hW'.2 i]
        exact ⟨fun hiI ↦ Finset.mem_biUnion.mpr ⟨i, hiI, hj⟩, fun hjJ ↦
          let ⟨i', hi'I, hj'⟩ := Finset.mem_biUnion.mp (hjJ : j ∈ I.1.biUnion blocks)
          (eq_or_ne i i').elim (· ▸ hi'I) fun hne ↦
            False.elim (Finset.disjoint_left.mp (hdisj hiK (hI hi'I) hne) hj hj')⟩
      · push Not at hex; rw [hg_nmem hex]
        exact ⟨fun hm ↦ (hW'.1 hm).elim, fun hjJ ↦
          let ⟨i, hiI, hjbi⟩ := Finset.mem_biUnion.mp (hjJ : j ∈ I.1.biUnion blocks)
          absurd hjbi (hex i (hI hiI))⟩⟩) fun W₀ hW₀ ↦ ?_
  have hgv_term (u : Fin N) (i : Fin n) (hgu : g u = termVert hnN' i) :
      ∃ (hu : u.1 < m), i ∈ K ∧ (⟨u.1, hu⟩ : Fin m) ∈ blocks i := by
    have hval := congrArg Fin.val hgu; have := i.2; rw [termVert_val] at hval
    dsimp only [g] at hval; split_ifs at hval with hu hex hu2 <;>
      simp only [termVert_val, sinkVert_val] at hval <;> try omega
    exact ⟨hu, (Fin.ext hval : hex.choose = i) ▸ hex.choose_spec.1,
      (Fin.ext hval : hex.choose = i) ▸ hex.choose_spec.2⟩
  have hu_term {u : Fin N} (hu : u.1 < m) (huW : u ∈ W₀) :
      ∃ i ∈ I.1, (⟨u.1, hu⟩ : Fin m) ∈ blocks i ∧ g u = termVert hnN' i := by
    obtain ⟨i, hiI, hj⟩ := Finset.mem_biUnion.mp ((hW₀.2 ⟨u.1, hu⟩).mp (hterm hu ▸ huW))
    exact ⟨i, hiI, hj, hterm hu ▸ hg_mem (hI hiI) hj⟩
  refine ⟨W₀.image g, ⟨by
    simp only [Finset.mem_image, not_exists, not_and]; intro u hu hgu
    by_cases hu1 : u.1 < m
    · obtain ⟨_, _, _, hgt⟩ := hu_term hu1 hu
      have hv := congrArg Fin.val (hgt.symm.trans hgu); simp at hv; omega
    · have hv := congrArg Fin.val hgu
      rw [hg_bulk hu1 fun h ↦ hW₀.1 (hsink h ▸ hu), sinkVert_val] at hv; omega, fun i ↦ ?_⟩, ?_⟩
  · simp only [Finset.mem_image]; refine ⟨fun ⟨u, hu, hgu⟩ ↦ ?_, fun hiI ↦ ?_⟩
    · obtain ⟨hu1, hiK, hj⟩ := hgv_term u i hgu; obtain ⟨i', hi'I, hj', _⟩ := hu_term hu1 hu
      exact (eq_or_ne i i').elim (· ▸ hi'I) fun hne ↦
        False.elim (Finset.disjoint_left.mp (hdisj hiK (hI hi'I) hne) hj hj')
    · obtain ⟨j, hj⟩ := hne i (hI hiI)
      exact ⟨termVert hmN j, (hW₀.2 j).mpr (Finset.mem_biUnion.mpr ⟨i, hiI, hj⟩),
        hg_mem (hI hiI) hj⟩
  · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
    by_cases hu1 : u.1 < m
    · obtain ⟨i, hiI, _, hgt⟩ := hu_term hu1 hu
      obtain ⟨hv1, _, hjv⟩ := hgv_term v i (heq.symm.trans hgt)
      exact hterm hv1 ▸ (hW₀.2 ⟨v.1, hv1⟩).mpr (Finset.mem_biUnion.mpr ⟨i, hiI, hjv⟩)
    · have hval := congrArg Fin.val heq; rw [hg_bulk hu1 fun h ↦ hW₀.1 (hsink h ▸ hu)] at hval
      dsimp only [g] at hval; split_ifs at hval <;>
        simp only [termVert_val, sinkVert_val] at hval <;>
        (first | omega | exact (Fin.ext (by omega : u.1 = v.1) : u = v) ▸ hu)

/-- **Proposition 6 (`ineqlift`)**: Any zero-lift of a valid inequality for $H_n$ along
nonempty pairwise disjoint blocks on its terminal support is valid for $H_m$. -/
theorem zeroLiftIneq_valid {n m : ℕ} {q : SVec n} (hq : IsValidIneq q)
    (blocks : Fin n → Finset (Fin m)) (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty)
    (hdisj : Set.Pairwise (ineqTermSupport q : Set (Fin n)) fun i j ↦
      Disjoint (blocks i) (blocks j)) : IsValidIneq (zeroLiftIneq q blocks) := by
  classical
  intro S' hS'; rw [dotDual_zeroLiftIneq blocks hne S']
  obtain ⟨S, hS, hcut⟩ := zeroLift_graph_realization (ineqTermSupport q) blocks hne hdisj hS'
  have hsum := hq S hS; rw [dotDual_apply] at hsum
  refine le_trans hsum (le_of_eq (Finset.sum_congr rfl fun I _ ↦ ?_))
  by_cases hI : I.1 ⊆ ineqTermSupport q
  · simp [hI, hcut I hI]
  · simp [hI, eq_zero_of_not_subset_ineqTermSupport hI]

/-- Specialization of Proposition 6 (`ineqlift`) to lifting from $H_n$ to $H_{n+1}$. -/
theorem zeroLiftIneq_succ_valid {n : ℕ} {q : SVec n} (hq : IsValidIneq q)
    (blocks : Fin n → Finset (Fin (n + 1))) (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty)
    (hdisj : Set.Pairwise (ineqTermSupport q : Set (Fin n)) fun i j ↦
      Disjoint (blocks i) (blocks j)) :
    IsValidIneq (zeroLiftIneq q blocks) := zeroLiftIneq_valid hq blocks hne hdisj

/-- Trivial zero-lifting preserves validity on $H_{n+1}$. -/
theorem trivialZeroLiftIneq_valid {n : ℕ} {q : SVec n} (hq : IsValidIneq q) :
    IsValidIneq (trivialZeroLiftIneq q) := fun S' hS' ↦ by
  rw [dotDual_trivialZeroLiftIneq]; exact hq (projSVec S') (projSVec_mem_hecCone hS')

/-! ### 1b. General MMI (`eq:mmig`) -/

/-- Coefficient vector of 3-party MMI (`eq:mmi`). -/
noncomputable def mmiIneq3 : SVec 3 :=
  Pi.single (mmiLhs 0) 1 + Pi.single (mmiLhs 1) 1 + Pi.single (mmiLhs 2) 1 -
    Pi.single (mmiRhs 0) 1 - Pi.single (mmiRhs 1) 1 - Pi.single (mmiRhs 2) 1 -
    Pi.single (mmiRhs 3) 1

/-- Pairing of `mmiIneq3` with $S \in \mathbb{R}^7$. -/
theorem dotDual_mmiIneq3 (S : SVec 3) :
    dotDual mmiIneq3 S = S (mmiLhs 0) + S (mmiLhs 1) + S (mmiLhs 2) -
      S (mmiRhs 0) - S (mmiRhs 1) - S (mmiRhs 2) - S (mmiRhs 3) := by
  simp only [mmiIneq3, dotDual_sub, dotDual_add, dotDual_single_one]

/-- `mmiIneq3` is valid for $H_3$. -/
theorem isValidIneq_mmiIneq3 : IsValidIneq mmiIneq3 := fun S hS ↦ by
  have h := mmi_valid_three hS; rw [dotDual_mmiIneq3]
  simp only [mmiLhs_zero, mmiLhs_one, mmiLhs_two, mmiRhs_zero, mmiRhs_one, mmiRhs_two,
    mmiRhs_three]; linarith

/-- General MMI inequality vector for pairwise disjoint $I, J, K \subseteq [n]$. -/
noncomputable def mmiIneqVec {n : ℕ} (I J K : TermSet n) (_hIJ : Disjoint I.1 J.1)
    (_hIK : Disjoint I.1 K.1) (_hJK : Disjoint J.1 K.1) : SVec n :=
  Pi.single ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ 1 +
    Pi.single ⟨I.1 ∪ K.1, I.2.mono Finset.subset_union_left⟩ 1 +
    Pi.single ⟨J.1 ∪ K.1, J.2.mono Finset.subset_union_left⟩ 1 -
    Pi.single I 1 - Pi.single J 1 - Pi.single K 1 -
    Pi.single ⟨I.1 ∪ J.1 ∪ K.1,
      I.2.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩ 1

/-- Pairing formula for `mmiIneqVec`. -/
theorem dotDual_mmiIneqVec {n : ℕ} (I J K : TermSet n) (hIJ : Disjoint I.1 J.1)
    (hIK : Disjoint I.1 K.1) (hJK : Disjoint J.1 K.1) (S : SVec n) :
    dotDual (mmiIneqVec I J K hIJ hIK hJK) S =
      S ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ +
        S ⟨I.1 ∪ K.1, I.2.mono Finset.subset_union_left⟩ +
        S ⟨J.1 ∪ K.1, J.2.mono Finset.subset_union_left⟩ - S I - S J - S K -
        S ⟨I.1 ∪ J.1 ∪ K.1,
          I.2.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩ := by
  simp only [mmiIneqVec, dotDual_sub, dotDual_add, dotDual_single_one]

/-- `mmiIneqVec` is a zero-lift of `mmiIneq3` along blocks `![I.1, J.1, K.1]`. -/
theorem mmiIneqVec_eq_zeroLiftIneq {n : ℕ} (I J K : TermSet n) (hIJ : Disjoint I.1 J.1)
    (hIK : Disjoint I.1 K.1) (hJK : Disjoint J.1 K.1) :
    mmiIneqVec I J K hIJ hIK hJK = zeroLiftIneq mmiIneq3 ![I.1, J.1, K.1] := by
  let blocks : Fin 3 → Finset (Fin n) := ![I.1, J.1, K.1]
  have hne : ∀ a, (blocks a).Nonempty := fun a ↦ by fin_cases a <;> simp [blocks, I.2, J.2, K.2]
  let f : TermSet 3 → TermSet n := fun T ↦ ⟨liftBlocksTermSet blocks T,
    liftBlocksTermSet_nonempty_of_subset (fun a _ ↦ hne a) (Finset.subset_univ _)⟩
  apply dotDual_injective; refine LinearMap.ext fun S ↦ ?_
  rw [dotDual_mmiIneqVec, dotDual_zeroLiftIneq_of_eq (fun a _ ↦ hne a) f (fun _ _ ↦ rfl),
    ← dotDual_apply mmiIneq3 (fun T ↦ S (f T)), dotDual_mmiIneq3]
  have hbi (T : TermSet 3) (A : TermSet n) (h : liftBlocksTermSet blocks T = A.1) :
      S (f T) = S A := congrArg S (Subtype.ext h)
  rw [hbi (mmiRhs 0) I (by ext; simp [liftBlocksTermSet_def, blocks, mmiRhs_zero]),
    hbi (mmiRhs 1) J (by ext; simp [liftBlocksTermSet_def, blocks, mmiRhs_one]),
    hbi (mmiRhs 2) K (by ext; simp [liftBlocksTermSet_def, blocks, mmiRhs_two]),
    hbi (mmiLhs 0) ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩
      (by ext; simp [liftBlocksTermSet_def, blocks, mmiLhs_zero]),
    hbi (mmiLhs 1) ⟨I.1 ∪ K.1, I.2.mono Finset.subset_union_left⟩
      (by ext; simp [liftBlocksTermSet_def, blocks, mmiLhs_one]),
    hbi (mmiLhs 2) ⟨J.1 ∪ K.1, J.2.mono Finset.subset_union_left⟩
      (by ext; simp [liftBlocksTermSet_def, blocks, mmiLhs_two]),
    hbi (mmiRhs 3) ⟨I.1 ∪ J.1 ∪ K.1, I.2.mono (Finset.subset_union_left.trans
      Finset.subset_union_left)⟩ (by ext; simp [liftBlocksTermSet_def, blocks, mmiRhs_three])]

/-- General MMI inequality vector is valid for $H_n$. -/
theorem isValidIneq_mmiIneqVec {n : ℕ} (I J K : TermSet n) (hIJ : Disjoint I.1 J.1)
    (hIK : Disjoint I.1 K.1) (hJK : Disjoint J.1 K.1) :
    IsValidIneq (mmiIneqVec I J K hIJ hIK hJK) := by
  rw [mmiIneqVec_eq_zeroLiftIneq]
  refine zeroLiftIneq_valid isValidIneq_mmiIneq3 ![I.1, J.1, K.1]
    (fun a _ ↦ by fin_cases a <;> simp [I.2, J.2, K.2]) fun a _ b _ hab ↦ ?_
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | simp [hIJ, hIK, hJK, hIJ.symm, hIK.symm, hJK.symm]

/-- **General MMI (`eq:mmig`)**: For any $S \in H_n$ and pairwise disjoint nonempty
$I, J, K \subseteq [n]$, $S_I + S_J + S_K + S_{I \cup J \cup K} \le
S_{I \cup J} + S_{I \cup K} + S_{J \cup K}$. -/
theorem mmi_valid_general {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n) {I J K : TermSet n}
    (hIJ : Disjoint I.1 J.1) (hIK : Disjoint I.1 K.1) (hJK : Disjoint J.1 K.1) :
    S I + S J + S K +
        S ⟨I.1 ∪ J.1 ∪ K.1, I.2.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩ ≤
      S ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ +
        S ⟨I.1 ∪ K.1, I.2.mono Finset.subset_union_left⟩ +
        S ⟨J.1 ∪ K.1, J.2.mono Finset.subset_union_left⟩ := by
  have h := isValidIneq_mmiIneqVec I J K hIJ hIK hJK S hS; rw [dotDual_mmiIneqVec] at h; linarith

/-! ### 2. Balanced inequalities and Lemma 3 (`lem:starbal`) -/

/-- The star-graph intersection matrix $D^n_{J, I} = |I \cap J|$ for nonempty
$I, J \subseteq [n]$. -/
def starBalanceMatrix (n : ℕ) : Matrix (TermSet n) (TermSet n) ℝ :=
  fun J I ↦ ((I.1 ∩ J.1).card : ℝ)

/-- Entry formula for `starBalanceMatrix`. -/
@[simp] theorem starBalanceMatrix_apply (n : ℕ) (J I : TermSet n) :
    starBalanceMatrix n J I = ((I.1 ∩ J.1).card : ℝ) := by rfl

/-- An inequality $q \cdot S \ge 0$ is balanced if $\sum_{I \ni j} q_I = 0$ for every
$j \in [n]$. -/
def IsBalanced {n : ℕ} (q : SVec n) : Prop :=
  ∀ j : Fin n, ∑ I : TermSet n, (if j ∈ I.1 then q I else 0) = 0

/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def {n : ℕ} (q : SVec n) :
    IsBalanced q = (∀ j : Fin n, ∑ I : TermSet n, (if j ∈ I.1 then q I else 0) = 0) := by rfl

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff {n : ℕ} (q : SVec n) :
    IsBalanced q ↔ ∀ j : Fin n, ∑ I : TermSet n, (if j ∈ I.1 then q I else 0) = 0 := by rfl

private lemma starBalanceMatrix_mulVec_apply {n : ℕ} (q : SVec n) (J : TermSet n) :
    (starBalanceMatrix n *ᵥ q) J =
      ∑ j : Fin n, if j ∈ J.1 then ∑ I : TermSet n, (if j ∈ I.1 then q I else 0) else 0 := by
  have hcard (I : TermSet n) : ((I.1 ∩ J.1).card : ℝ) * q I =
      ∑ j : Fin n, if j ∈ J.1 then (if j ∈ I.1 then q I else 0) else 0 := by
    rw [show I.1 ∩ J.1 = Finset.univ.filter fun j ↦ j ∈ J.1 ∧ j ∈ I.1 from by
        ext; simp [and_comm], Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j ∈ J.1 <;> by_cases hi : j ∈ I.1 <;> simp [hj, hi]
  simp only [Matrix.mulVec, dotProduct, starBalanceMatrix_apply]
  simp_rw [hcard]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ J.1 <;> simp [hj]

/-- **Lemma 3 (`lem:starbal`)**: An inequality $q \cdot S \ge 0$ is balanced if and only if
$D^n q = 0$. -/
theorem isBalanced_iff_mulVec_eq_zero {n : ℕ} (q : SVec n) :
    IsBalanced q ↔ starBalanceMatrix n *ᵥ q = 0 := by
  refine ⟨fun hbal ↦ funext fun J ↦ by
    rw [starBalanceMatrix_mulVec_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hbal j], fun hmul j ↦ ?_⟩
  have h0 := congrFun hmul ⟨{j}, Finset.singleton_nonempty j⟩
  rw [starBalanceMatrix_mulVec_apply, Pi.zero_apply, Finset.sum_eq_single j
    (fun _ _ hjne ↦ by simp [hjne]) fun h ↦ False.elim (h (Finset.mem_univ _))] at h0
  simpa using h0

/-! ### 3. Proposition 7 (`prop:facetlift`) -/

/-- Trivial zero-lifting preserves balance (if and only if). -/
theorem trivialZeroLiftIneq_isBalanced_iff {n : ℕ} (q : SVec n) :
    IsBalanced (trivialZeroLiftIneq q) ↔ IsBalanced q := by
  have hcast (i : Fin n) :
      (∑ J : TermSet (n + 1), if i.castSucc ∈ J.1 then trivialZeroLiftIneq q J else 0) =
        ∑ I : TermSet n, if i ∈ I.1 then q I else 0 := by
    rw [sum_termSetSucc_eq_of_last _ fun J hJ ↦ by simp [hJ]]
    exact Finset.sum_congr rfl fun I _ ↦ by simp [liftTermSet_val]
  refine ⟨fun hb i ↦ (hcast i).symm.trans (hb i.castSucc), fun hb j ↦ ?_⟩
  cases j using Fin.lastCases with
  | last => exact Finset.sum_eq_zero fun J _ ↦ by by_cases hl : Fin.last n ∈ J.1 <;> simp [hl]
  | cast i => rw [hcast i]; exact hb i

private lemma projSVec_starSVec_insert_last {n : ℕ} (J : TermSet n) :
    projSVec (starSVec (n + 1)
      ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩) =
      fun I ↦ ((I.1 ∩ J.1).card : ℝ) := by
  ext I; rw [projSVec_apply, starSVec_apply]
  have hinter : (liftTermSet I).1 ∩ insert (Fin.last n) (liftTermSet J).1 =
      (I.1 ∩ J.1).map Fin.castSuccEmb := by
    ext x; cases x using Fin.lastCases <;> simp [liftTermSet_val]
  rw [hinter, Finset.card_map, ite_eq_right_iff.mpr fun h ↦ absurd
    (h.2 (Finset.mem_insert_self _ _)) (last_notMem_liftTermSet I), sub_zero]

/-- **Proposition 7 (`prop:facetlift`)**: The trivial zero-lift of a balanced facet of $H_n$ is
a balanced facet of $H_{n+1}$. -/
theorem trivialZeroLiftIneq_isFacetIneq {n : ℕ} {q : SVec n} (hf : IsFacetIneq q)
    (hb : IsBalanced q) :
    IsFacetIneq (trivialZeroLiftIneq q) ∧ IsBalanced (trivialZeroLiftIneq q) := by
  refine ⟨?_, (trivialZeroLiftIneq_isBalanced_iff q).mpr hb⟩
  obtain ⟨hq_valid, hq_ne, r, hr_lin, hr_mem, hr_root⟩ :=
    (isFacetIneq_iff_exists_linIndep_roots q).mp hf
  have h2n : 2 ≤ 2 ^ n :=
    Nat.one_lt_two_pow (by rintro rfl; exact hq_ne (funext fun I ↦ Fin.elim0 I.2.choose))
  let e : Fin (2 ^ (n + 1) - 2) ≃ Fin (2 ^ n - 2) ⊕ (TermSet n ⊕ Unit) := (Fintype.equivOfCardEq
    (by simp only [Fintype.card_sum, Fintype.card_fin, card_termSet, Fintype.card_unit, pow_succ]
        omega)).symm
  let r_lift : Fin (2 ^ n - 2) ⊕ (TermSet n ⊕ Unit) → SVec (n + 1) := Sum.elim
    (fun j ↦ zeroLiftSVec (r j))
    (Sum.elim (fun J ↦ starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1,
        Finset.insert_nonempty _ _⟩)
      (fun _ ↦ starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩))
  have hmul0 := (isBalanced_iff_mulVec_eq_zero q).mp hb
  have hmem : ∀ x, r_lift x ∈ hecCone (n + 1) := by
    rintro (j | J | ⟨⟩) <;> [exact zeroLiftSVec_mem_hecCone (hr_mem j);
      exact starSVec_mem_hecCone _ _; exact starSVec_mem_hecCone _ _]
  have hroot : ∀ x, dotDual (trivialZeroLiftIneq q) (r_lift x) = 0 := by
    rintro (j | J | ⟨⟩) <;> rw [dotDual_trivialZeroLiftIneq]
    · simp [r_lift, hr_root j]
    · dsimp only [r_lift, Sum.elim_inr, Sum.elim_inl]; rw [projSVec_starSVec_insert_last]
      simpa [dotDual_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul0 J
    · simp [r_lift, starSVec_apply]
  exact isFacetIneq_of_linIndep_roots (trivialZeroLiftIneq_valid hq_valid)
    (fun h0 ↦ hq_ne (funext fun I ↦ by simpa using congrFun h0 (liftTermSet I)))
    (r_lift ∘ e) ((linearIndependent_facetLift_block r hr_lin).comp e e.injective)
    (fun k ↦ hmem (e k)) fun k ↦ hroot (e k)

/-! ### 4. Symmetry invariance and Proposition 8 (`prop:sal`) -/

private lemma extSymAction_one {n : ℕ} (S : SVec n) :
    extSymAction (1 : Equiv.Perm (Fin (n + 1))) S = S := by ext I; simp

/-- Extended terminal symmetry $Sym_{n+1}$ preserves validity of inequalities. -/
theorem extSymAction_isValidIneq_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (q : SVec n) :
    IsValidIneq (extSymAction σ q) ↔ IsValidIneq q :=
  ⟨fun h S hS ↦ (dotDual_extSymAction σ q S) ▸ h _ ((extSymAction_mem_hecCone σ).mpr hS),
    fun h S hS ↦ (dotDual_extSymAction_left σ q S).symm ▸
      h _ ((extSymAction_mem_hecCone σ⁻¹).mpr hS)⟩

/-- Extended terminal symmetry $Sym_{n+1}$ preserves facets of $H_n$. -/
theorem extSymAction_isFacetIneq_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (q : SVec n) :
    IsFacetIneq (extSymAction σ q) ↔ IsFacetIneq q := by
  have hdir (τ : Equiv.Perm (Fin (n + 1))) (p : SVec n) (hp : IsFacetIneq p) :
      IsFacetIneq (extSymAction τ p) := by
    obtain ⟨hp_val, hp_ne, r, hr_lin, hr_mem, hr_root⟩ :=
      (isFacetIneq_iff_exists_linIndep_roots p).mp hp
    exact isFacetIneq_of_linIndep_roots ((extSymAction_isValidIneq_iff τ p).mpr hp_val)
      (fun h0 ↦ hp_ne ((extSymAction τ).injective (h0.trans (map_zero _).symm)))
      (fun k ↦ extSymAction τ (r k))
      (hr_lin.map' (extSymAction τ).toLinearMap (LinearEquiv.ker (extSymAction τ)))
      (fun k ↦ (extSymAction_mem_hecCone τ).mpr (hr_mem k))
      fun k ↦ by rw [dotDual_extSymAction, hr_root k]
  refine ⟨fun h ↦ ?_, hdir σ q⟩
  have h1 := hdir σ⁻¹ (extSymAction σ q) h
  rwa [← extSymAction_mul, inv_mul_cancel, extSymAction_one] at h1

/-- General subadditivity inequality vector $S_I + S_J - S_{I \cup J}$. -/
noncomputable def saIneqVec {n : ℕ} (I J : TermSet n) (_hdisj : Disjoint I.1 J.1) : SVec n :=
  Pi.single I 1 + Pi.single J 1 - Pi.single ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ 1

/-- Pairing formula for `saIneqVec`: $\langle q, S \rangle = S_I + S_J - S_{I \cup J}$. -/
theorem dotDual_saIneqVec {n : ℕ} (I J : TermSet n) (hdisj : Disjoint I.1 J.1)
    (S : SVec n) : dotDual (saIneqVec I J hdisj) S =
      S I + S J - S ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ := by
  simp only [saIneqVec, dotDual_sub, dotDual_add, dotDual_single_one]

/-- Every general subadditivity inequality vector is valid for $H_n$. -/
theorem isValidIneq_saIneqVec {n : ℕ} (I J : TermSet n) (hdisj : Disjoint I.1 J.1) :
    IsValidIneq (saIneqVec I J hdisj) := fun S hS ↦ by
  rw [dotDual_saIneqVec]; linarith [subadditivity_hecCone hS I J]

/-- Singleton subadditivity inequality vector $S_i + S_j - S_{ij}$ for $i \ne j \in [n]$. -/
noncomputable def singletonSAIneq {n : ℕ} {i j : Fin n} (hij : i ≠ j) : SVec n :=
  saIneqVec ⟨{i}, Finset.singleton_nonempty i⟩ ⟨{j}, Finset.singleton_nonempty j⟩
    (Finset.disjoint_singleton.mpr hij)

/-- Pairing formula for `singletonSAIneq`. -/
theorem dotDual_singletonSAIneq {n : ℕ} {i j : Fin n} (hij : i ≠ j) (S : SVec n) :
    dotDual (singletonSAIneq hij) S =
      S ⟨{i}, Finset.singleton_nonempty i⟩ + S ⟨{j}, Finset.singleton_nonempty j⟩ -
        S ⟨{i, j}, Finset.insert_nonempty _ _⟩ := by rw [singletonSAIneq, dotDual_saIneqVec]; rfl

/-- Every singleton SA inequality is balanced. -/
theorem isBalanced_singletonSAIneq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsBalanced (singletonSAIneq hij) := fun k ↦ by
  have h := dotDual_singletonSAIneq hij (fun I ↦ if k ∈ I.1 then (1 : ℝ) else 0)
  rw [dotDual_apply] at h; simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]

private def liftPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if hx : x.1 < n then (π ⟨x.1, hx⟩).castSucc else Fin.last n
  invFun x := if hx : x.1 < n then (π⁻¹ ⟨x.1, hx⟩).castSucc else Fin.last n
  left_inv x := by cases x using Fin.lastCases <;> simp
  right_inv x := by cases x using Fin.lastCases <;> simp

private lemma liftPerm_inv {n : ℕ} (π : Equiv.Perm (Fin n)) : (liftPerm π)⁻¹ = liftPerm π⁻¹ := rfl

private lemma extSymTermSet_liftPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (I : TermSet n) :
    extSymTermSet (liftPerm π) I = ⟨I.1.map π.toEmbedding, I.2.map⟩ := by
  apply Subtype.ext; ext i; rw [mem_extSymTermSet_iff]
  change ((liftPerm π)⁻¹ (Fin.last n) ∈ (liftTermSet I).1) ≠
    ((liftPerm π)⁻¹ i.castSucc ∈ (liftTermSet I).1) ↔ _
  rw [show (liftPerm π)⁻¹ (Fin.last n) = Fin.last n by simp [liftPerm],
    show (liftPerm π)⁻¹ i.castSucc = (π⁻¹ i).castSucc by simp [liftPerm, i.2],
    eq_false (last_notMem_liftTermSet I)]
  simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
    exists_eq_right, ne_eq, eq_iff_iff, false_iff, not_not, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨π⁻¹ i, h, π.apply_symm_apply i⟩, fun ⟨_, hj, hji⟩ ↦ by simpa [← hji] using hj⟩

private lemma extSymAction_liftPerm_singletonSA {n : ℕ} (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    extSymAction (liftPerm π) (singletonSAIneq hij) = singletonSAIneq (π.injective.ne hij) :=
  dotDual_injective <| LinearMap.ext fun S ↦ by
    rw [dotDual_extSymAction_left, liftPerm_inv, dotDual_singletonSAIneq, dotDual_singletonSAIneq]
    simp only [extSymAction_apply, liftPerm_inv, inv_inv, extSymTermSet_liftPerm,
      Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]

private lemma bellPairSVec_last_apply {n : ℕ} (u : Fin n) (K : TermSet n) :
    bellPairSVec u.castSucc (Fin.last n) (Fin.castSucc_ne_last u) K =
      if u ∈ K.1 then 1 else 0 := by simp [bellPairSVec_apply, liftTermSet_val]

/-- **Proposition 8 (sufficiency)**: For all $n \ge 2$ and $i \ne j \in [n]$, the singleton SA
inequality $S_i + S_j \ge S_{ij}$ defines a facet of $H_n$. -/
theorem isFacetIneq_singletonSA {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    IsFacetIneq (singletonSAIneq hij) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let r : Fin (2 ^ 2 - 2) → SVec 2 := fun k ↦ if k.1 = 0 then
      bellPairSVec i.castSucc (Fin.last 2) (Fin.castSucc_ne_last i) else
      bellPairSVec j.castSucc (Fin.last 2) (Fin.castSucc_ne_last j)
    have hne : singletonSAIneq hij ≠ 0 := fun h0 ↦ by
      have h2 := congrArg (dotDual ·
        (bellPairSVec i.castSucc j.castSucc (Fin.castSucc_injective 2 |>.ne hij))) h0
      rw [dotDual_singletonSAIneq] at h2; simp [hij, hij.symm] at h2
    refine isFacetIneq_of_linIndep_roots (isValidIneq_saIneqVec _ _ _) hne r (by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      have hk0 := congrFun hg ⟨{i}, Finset.singleton_nonempty i⟩
      have hk1 := congrFun hg ⟨{j}, Finset.singleton_nonempty j⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk0 hk1
      let h0 : Fin (2 ^ 2 - 2) := ⟨0, by decide⟩; let h1 : Fin (2 ^ 2 - 2) := ⟨1, by decide⟩
      have h01 : (Finset.univ : Finset (Fin (2 ^ 2 - 2))) = {h0, h1} := by decide
      rw [h01, Finset.sum_pair (by decide)] at hk0 hk1
      simp only [r, h0, h1, ↓reduceIte, one_ne_zero] at hk0 hk1
      rw [bellPairSVec_last_apply, bellPairSVec_last_apply] at hk0 hk1
      fin_cases k <;> [simpa [hij.symm] using hk0; simpa [hij] using hk1])
      (fun k ↦ by fin_cases k <;> exact bellPairSVec_mem_hecCone _ _ _) fun k ↦ by
        fin_cases k <;> [simp only [r, ↓reduceIte]; simp only [r, one_ne_zero, ↓reduceIte]] <;>
          { rw [dotDual_singletonSAIneq]; simp only [bellPairSVec_last_apply]
            simp [hij, hij.symm] }
  | succ n hn ih =>
    let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hcast_ne : a.castSucc ≠ b.castSucc := Fin.castSucc_injective n |>.ne hab
    have htriv : IsFacetIneq (singletonSAIneq hcast_ne) := by
      have h1 := (trivialZeroLiftIneq_isFacetIneq (ih hab) (isBalanced_singletonSAIneq hab)).1
      have hlt (s : Finset (Fin n)) (hs) : liftTermSet ⟨s, hs⟩ =
          ⟨s.map Fin.castSuccEmb, hs.map⟩ := Subtype.ext (liftTermSet_val _)
      rwa [show trivialZeroLiftIneq (singletonSAIneq hab) = singletonSAIneq hcast_ne from
        dotDual_injective <| LinearMap.ext fun S ↦ by
          simp only [dotDual_trivialZeroLiftIneq, dotDual_singletonSAIneq, projSVec_apply, hlt,
            Finset.map_singleton, Finset.map_insert, Fin.castSuccEmb_apply]] at h1
    let π₁ := Equiv.swap a.castSucc i; let π := Equiv.swap (π₁ b.castSucc) j * π₁
    have hπa : π a.castSucc = i := by
      have h1 : π₁ a.castSucc = i := Equiv.swap_apply_left _ _
      change Equiv.swap (π₁ b.castSucc) j (π₁ a.castSucc) = i
      rw [h1]; exact Equiv.swap_apply_of_ne_of_ne
        (fun he ↦ hcast_ne (π₁.injective (h1.trans he))) hij
    have hπb : π b.castSucc = j := Equiv.swap_apply_left _ _
    have hcong : ∀ {i₁ i₂ j₁ j₂ : Fin (n + 1)} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂), i₁ = i₂ →
        j₁ = j₂ → singletonSAIneq h₁ = singletonSAIneq h₂ := by rintro _ _ _ _ _ _ rfl rfl; rfl
    rw [← hcong (π.injective.ne hcast_ne) hij hπa hπb,
      ← extSymAction_liftPerm_singletonSA π hcast_ne, extSymAction_isFacetIneq_iff]; exact htriv

private lemma isFacetIneq_saIneqVec_false_of_card_ge_two {n : ℕ} {A B : TermSet n}
    (hAB : Disjoint A.1 B.1) (hB2 : 2 ≤ B.1.card) (hfAB : IsFacetIneq (saIneqVec A B hAB)) :
    False := by
  obtain ⟨x, hxB⟩ := B.2
  let B₁ : TermSet n := ⟨{x}, Finset.singleton_nonempty x⟩
  let B₂ : TermSet n :=
    ⟨B.1.erase x, by rw [← Finset.card_pos, Finset.card_erase_of_mem hxB]; omega⟩
  have hAB₁ : Disjoint A.1 B₁.1 :=
    Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hAB hxB)
  have hAB₂ : Disjoint A.1 B₂.1 := hAB.mono_right (Finset.erase_subset x B.1)
  have hB₁₂ : Disjoint B₁.1 B₂.1 := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x B.1)
  let q := saIneqVec A B hAB; let q₁ := saIneqVec A B₁ hAB₁
  have hdecomp : q = q₁ + saIneqVec A B₂ hAB₂ + mmiIneqVec A B₁ B₂ hAB₁ hAB₂ hB₁₂ :=
    dotDual_injective <| LinearMap.ext fun S ↦ by
      rw [dotDual_add, dotDual_add, dotDual_saIneqVec, dotDual_saIneqVec, dotDual_saIneqVec,
        dotDual_mmiIneqVec, show (⟨A.1 ∪ B.1, A.2.mono Finset.subset_union_left⟩ : TermSet n) =
          ⟨A.1 ∪ B₁.1 ∪ B₂.1, A.2.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩
          from Subtype.ext (by
            dsimp only [B₁, B₂]; rw [Finset.union_assoc, Finset.singleton_union,
              Finset.insert_erase hxB]),
        show (⟨B₁.1 ∪ B₂.1, B₁.2.mono Finset.subset_union_left⟩ : TermSet n) = B from
          Subtype.ext (Finset.insert_erase hxB)]; ring
  let τ := hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q))
  let F₁ := hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q₁))
  have hτ_le_F₁ : τ ≤ F₁ := fun S ⟨hSC, hSq⟩ ↦ ⟨hSC, by
    change dotDual q₁ S = 0; have hq0 : dotDual q S = 0 := hSq
    rw [hdecomp, dotDual_add, dotDual_add] at hq0
    linarith [isValidIneq_saIneqVec A B₁ hAB₁ S hSC, isValidIneq_saIneqVec A B₂ hAB₂ S hSC,
      isValidIneq_mmiIneqVec A B₁ B₂ hAB₁ hAB₂ hB₁₂ S hSC]⟩
  obtain ⟨a, haA⟩ := A.2
  rcases hfAB.isFacetOf.eq_or_eq_of_le
      (PointedCone.isFaceOf_inf_ker (isValidIneq_saIneqVec A B₁ hAB₁)) hτ_le_F₁ with hFτ | hFC
  · obtain ⟨z, hzB₂⟩ := B₂.2
    have huv : a.castSucc ≠ z.castSucc :=
      Fin.castSucc_injective n |>.ne fun h ↦ Finset.disjoint_left.mp hAB₂ haA (h ▸ hzB₂)
    let S := bellPairSVec a.castSucc z.castSucc huv
    have hq0 : dotDual q S = 0 := (Submodule.mem_inf.mp ((SetLike.ext_iff.mp hFτ S).mp
      (Submodule.mem_inf.mpr ⟨bellPairSVec_mem_hecCone _ _ huv, by
        change dotDual q₁ S = 0; rw [dotDual_saIneqVec]
        simp [S, haA, Finset.disjoint_right.mp hAB₂ hzB₂,
          Finset.disjoint_left.mp hAB₁ haA, Finset.disjoint_right.mp hB₁₂ hzB₂]⟩))).2
    rw [dotDual_saIneqVec] at hq0; simp [S, haA, Finset.disjoint_right.mp hAB₂ hzB₂,
      Finset.disjoint_left.mp hAB haA, Finset.erase_subset x B.1 hzB₂] at hq0
  · have hax : a ≠ x := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hxB)
    have hq0 : dotDual q₁ (bellPairSVec a.castSucc x.castSucc
        (Fin.castSucc_injective n |>.ne hax)) = 0 :=
      (Submodule.mem_inf.mp ((SetLike.ext_iff.mp hFC _).mpr (bellPairSVec_mem_hecCone _ _ _))).2
    rw [dotDual_saIneqVec] at hq0; simp [haA, hax, Finset.disjoint_right.mp hAB hxB, B₁] at hq0

private lemma saIneqVec_eq_singletonSAIneq {n : ℕ} {I J : TermSet n} (hdisj : Disjoint I.1 J.1)
    {i j : Fin n} (hi : I.1 = {i}) (hj : J.1 = {j}) :
    ∃ hij : i ≠ j, saIneqVec I J hdisj = singletonSAIneq hij := by
  have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisj
    (hi ▸ Finset.mem_singleton_self i) (heq ▸ hj ▸ Finset.mem_singleton_self j)
  obtain ⟨rfl, rfl⟩ : I = ⟨{i}, Finset.singleton_nonempty i⟩ ∧
      J = ⟨{j}, Finset.singleton_nonempty j⟩ := ⟨Subtype.ext hi, Subtype.ext hj⟩
  exact ⟨hij, dotDual_injective (LinearMap.ext fun S ↦ by
    rw [dotDual_saIneqVec, dotDual_singletonSAIneq]; rfl)⟩

/-- **Proposition 8 (`prop:sal`)**: For $n \ge 2$ and disjoint nonempty $I, J \subseteq [n]$, the
general SA inequality $S_I + S_J \ge S_{I \cup J}$ defines a facet of $H_n$ iff
$|I| = 1$ and $|J| = 1$. -/
theorem isFacetIneq_saIneqVec_iff {n : ℕ} (hn : 2 ≤ n) (I J : TermSet n)
    (hdisj : Disjoint I.1 J.1) :
    IsFacetIneq (saIneqVec I J hdisj) ↔ I.1.card = 1 ∧ J.1.card = 1 := by
  refine ⟨fun hf ↦ by
    by_contra hnot; have := I.2.card_pos; have := J.2.card_pos
    by_cases hJ2 : 2 ≤ J.1.card
    · exact isFacetIneq_saIneqVec_false_of_card_ge_two hdisj hJ2 hf
    · have hcomm : saIneqVec I J hdisj = saIneqVec J I hdisj.symm :=
        dotDual_injective <| LinearMap.ext fun S ↦ by
          rw [dotDual_saIneqVec, dotDual_saIneqVec, show (⟨I.1 ∪ J.1,
            I.2.mono Finset.subset_union_left⟩ : TermSet n) = ⟨J.1 ∪ I.1,
            J.2.mono Finset.subset_union_left⟩ from Subtype.ext (Finset.union_comm _ _)]; ring
      exact isFacetIneq_saIneqVec_false_of_card_ge_two hdisj.symm (by omega) (hcomm ▸ hf),
    fun ⟨hIc, hJc⟩ ↦ by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hIc; obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hJc
      obtain ⟨hij, heq⟩ := saIneqVec_eq_singletonSAIneq hdisj hi hj
      exact heq ▸ isFacetIneq_singletonSA hn hij⟩

/-- **Proposition 8 ($Sym_{n+1}$-orbit form, `prop:sal`)**: For $n \ge 2$, any extended-symmetry
image $\sigma \cdot (S_I + S_J - S_{I \cup J})$ is a facet of $H_n$ iff it lies in the
$Sym_{n+1}$-orbit of a singleton SA inequality $S_i + S_j \ge S_{ij}$ ($i \ne j \in [n]$). -/
theorem isFacetIneq_extSymAction_saIneqVec_iff {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin (n + 1))) (I J : TermSet n) (hdisj : Disjoint I.1 J.1) :
    IsFacetIneq (extSymAction σ (saIneqVec I J hdisj)) ↔
      ∃ (τ : Equiv.Perm (Fin (n + 1))) (i j : Fin n) (hij : i ≠ j),
        extSymAction σ (saIneqVec I J hdisj) = extSymAction τ (singletonSAIneq hij) := by
  refine ⟨fun hf ↦ ?_, fun ⟨τ, i, j, hij, heq⟩ ↦ by
    rw [heq, extSymAction_isFacetIneq_iff]; exact isFacetIneq_singletonSA hn hij⟩
  rw [extSymAction_isFacetIneq_iff, isFacetIneq_saIneqVec_iff hn I J hdisj] at hf
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hf.1; obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hf.2
  obtain ⟨hij, heq⟩ := saIneqVec_eq_singletonSAIneq hdisj hi hj; exact ⟨σ, i, j, hij, by rw [heq]⟩

/-! ### 5. Superbalanced inequalities and Lemma 4 (`lem:sb`) -/

/-- An inequality $q \cdot S \ge 0$ is superbalanced if every inequality in its $Sym_{n+1}$
symmetry orbit is balanced. -/
def IsSuperbalanced {n : ℕ} (q : SVec n) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)), IsBalanced (extSymAction σ q)

/-- Definitional unfolding of `IsSuperbalanced`. -/
theorem isSuperbalanced_def {n : ℕ} (q : SVec n) :
    IsSuperbalanced q = (∀ σ : Equiv.Perm (Fin (n + 1)), IsBalanced (extSymAction σ q)) := by rfl

/-- Characterization of `IsSuperbalanced`. -/
theorem isSuperbalanced_iff {n : ℕ} (q : SVec n) :
    IsSuperbalanced q ↔ ∀ σ : Equiv.Perm (Fin (n + 1)), IsBalanced (extSymAction σ q) := by rfl

/-- Superbalance is invariant under $Sym_{n+1}$. -/
theorem extSymAction_isSuperbalanced_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (q : SVec n) :
    IsSuperbalanced (extSymAction σ q) ↔ IsSuperbalanced q := by
  refine ⟨fun h τ ↦ ?_, fun h τ ↦ by rw [← extSymAction_mul]; exact h (τ * σ)⟩
  have h1 := h (τ * σ⁻¹); rwa [← extSymAction_mul, mul_assoc, inv_mul_cancel, mul_one] at h1

/-- The upper-set coefficient sum $\tilde{q}_I = \sum_{I \subseteq J \subseteq [n]} q_J$
(`eq:qtilde`). -/
def qTilde {n : ℕ} (q : SVec n) (I : Finset (Fin n)) : ℝ :=
  ∑ J : TermSet n, if I ⊆ J.1 then q J else 0

/-- Definitional unfolding of `qTilde`. -/
theorem qTilde_def {n : ℕ} (q : SVec n) (I : Finset (Fin n)) :
    qTilde q I = ∑ J : TermSet n, if I ⊆ J.1 then q J else 0 := by rfl

/-- Balance in terms of `qTilde`: $q$ is balanced iff $\tilde{q}_{\{i\}} = 0$ for all $i \in [n]$.
-/
theorem isBalanced_iff_qTilde {n : ℕ} (q : SVec n) :
    IsBalanced q ↔ ∀ i : Fin n, qTilde q {i} = 0 := by simp [IsBalanced, qTilde_def]

private lemma qTilde_extSymAction_singleton_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (q : SVec n)
    (i : Fin n) :
    qTilde (extSymAction σ q) {i} = ∑ K : TermSet n,
      if (σ.symm (Fin.last n) ∈ (liftTermSet K).1) ≠
          (σ.symm i.castSucc ∈ (liftTermSet K).1) then q K else 0 := by
  rw [qTilde_def]; simp_rw [Finset.singleton_subset_iff, extSymAction_apply]
  rw [← (extSymTermSet σ).sum_comp]; refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← extSymTermSet_mul, inv_mul_cancel, extSymTermSet_one]
  exact if_congr (mem_extSymTermSet_iff σ K i) rfl rfl

private lemma qTilde_extSymAction_single_of_iff {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (q : SVec n) {i : Fin n} (j : Fin n) (h : ∀ K : TermSet n,
      ((σ.symm (Fin.last n) ∈ (liftTermSet K).1) ≠
        (σ.symm i.castSucc ∈ (liftTermSet K).1)) ↔ j ∈ K.1) :
    qTilde (extSymAction σ q) {i} = qTilde q {j} := by
  rw [qTilde_extSymAction_singleton_eq, qTilde_def]
  exact Finset.sum_congr rfl fun K _ ↦
    if_congr ((h K).trans Finset.singleton_subset_iff.symm) rfl rfl

private lemma qTilde_extSymAction_both {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} (q : SVec n)
    {i j₁ j₂ : Fin n} (hl : σ.symm (Fin.last n) = j₁.castSucc)
    (hi : σ.symm i.castSucc = j₂.castSucc) :
    qTilde (extSymAction σ q) {i} = qTilde q {j₁} + qTilde q {j₂} - 2 * qTilde q {j₁, j₂} := by
  rw [qTilde_extSymAction_singleton_eq, qTilde_def, qTilde_def, qTilde_def]
  have hpt (K : TermSet n) :
      (if (σ.symm (Fin.last n) ∈ (liftTermSet K).1) ≠
          (σ.symm i.castSucc ∈ (liftTermSet K).1) then q K else 0) =
        (if ({j₁} : Finset (Fin n)) ⊆ K.1 then q K else 0) +
          (if ({j₂} : Finset (Fin n)) ⊆ K.1 then q K else 0) -
          2 * (if ({j₁, j₂} : Finset (Fin n)) ⊆ K.1 then q K else 0) := by
    simp only [hl, hi, liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
      exists_eq_right, Finset.singleton_subset_iff, Finset.insert_subset_iff]
    by_cases hp1 : j₁ ∈ K.1 <;> by_cases hp2 : j₂ ∈ K.1 <;> simp [hp1, hp2]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Explicit reflection identity (`eq:sbsim`, L1756): under transposition
$j \leftrightarrow N$, $\tilde{q}'_{\{i\}} = \tilde{q}_{\{i\}} + \tilde{q}_{\{j\}} -
2\tilde{q}_{\{i,j\}}$ for $i \ne j$, and $\tilde{q}'_{\{j\}} = \tilde{q}_{\{j\}}$. -/
theorem qTilde_swap_last {n : ℕ} (q : SVec n) (i j : Fin n) :
    qTilde (extSymAction (Equiv.swap j.castSucc (Fin.last n)) q) {i} =
      if i = j then qTilde q {j} else qTilde q {i} + qTilde q {j} - 2 * qTilde q {i, j} := by
  let τ := Equiv.swap j.castSucc (Fin.last n)
  have hl : τ.symm (Fin.last n) = j.castSucc := by simp [τ]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact qTilde_extSymAction_single_of_iff q i fun K ↦ by
      rw [hl, show τ.symm i.castSucc = Fin.last n by simp [τ]]; simp [liftTermSet_val]
  · have hi : τ.symm i.castSucc = i.castSucc := by
      rw [Equiv.symm_swap]; exact Equiv.swap_apply_of_ne_of_ne
        (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_ne_last i)
    simp only [hij, ↓reduceIte]; rw [qTilde_extSymAction_both q hl hi, Finset.pair_comm j i]; ring

/-- **Lemma 4 (`lem:sb`)**: An inequality $q \cdot S \ge 0$ is superbalanced if and only if
$\tilde{q}_I = 0$ for every nonempty $I \subseteq [n]$ with $|I| \le 2$. -/
theorem isSuperbalanced_iff_qTilde_eq_zero {n : ℕ} (q : SVec n) :
    IsSuperbalanced q ↔ ∀ I : TermSet n, I.1.card ≤ 2 → qTilde q I.1 = 0 := by
  refine ⟨fun hsb I hcard ↦ ?_, fun hzero σ ↦ ?_⟩
  · have hsing (i : Fin n) : qTilde q {i} = 0 :=
      (isBalanced_iff_qTilde q).mp (extSymAction_one q ▸ hsb 1) i
    by_cases h1 : I.1.card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; rw [hi]; exact hsing i
    · obtain ⟨i, j, hij, hij_eq⟩ :=
        Finset.card_eq_two.mp (show I.1.card = 2 from by have := I.2.card_pos; omega)
      have hsw := (isBalanced_iff_qTilde _).mp (hsb (Equiv.swap j.castSucc (Fin.last n))) i
      rw [qTilde_swap_last, ite_eq_right_iff.mpr fun h ↦ absurd h hij, hsing i, hsing j] at hsw
      rw [hij_eq]; linarith
  · rw [isBalanced_iff_qTilde]; intro i
    have hz1 (a : Fin n) : qTilde q {a} = 0 := hzero ⟨{a}, Finset.singleton_nonempty a⟩ (by simp)
    by_cases ha : σ.symm (Fin.last n) = Fin.last n
    · obtain ⟨j, hj⟩ := castSucc_eq_of_ne_last fun h ↦
        (Fin.castSucc_ne_last i).symm (σ.symm.injective (ha.trans h.symm))
      rw [qTilde_extSymAction_single_of_iff q j fun K ↦ by
        rw [ha, hj]; simp [liftTermSet_val], hz1]
    · obtain ⟨j₁, hl⟩ := castSucc_eq_of_ne_last ha
      by_cases hb : σ.symm i.castSucc = Fin.last n
      · rw [qTilde_extSymAction_single_of_iff q j₁ fun K ↦ by
          rw [hl, hb]; simp [liftTermSet_val], hz1]
      · obtain ⟨j₂, hi2⟩ := castSucc_eq_of_ne_last hb
        rw [qTilde_extSymAction_both q hl hi2, hz1 j₁, hz1 j₂,
          hzero ⟨{j₁, j₂}, Finset.insert_nonempty _ _⟩ Finset.card_le_two]; ring

private lemma qTilde_mmiIneq3_eq (I : Finset (Fin 3)) :
    qTilde mmiIneq3 I =
      (if I ⊆ (mmiLhs 0).1 then (1 : ℝ) else 0) + (if I ⊆ (mmiLhs 1).1 then 1 else 0) +
        (if I ⊆ (mmiLhs 2).1 then 1 else 0) - (if I ⊆ (mmiRhs 0).1 then 1 else 0) -
        (if I ⊆ (mmiRhs 1).1 then 1 else 0) - (if I ⊆ (mmiRhs 2).1 then 1 else 0) -
        (if I ⊆ (mmiRhs 3).1 then 1 else 0) := by
  classical
  have hs (J : TermSet 3) : (∑ K ∈ Finset.univ.filter (I ⊆ ·.1), Pi.single J (1 : ℝ) K) =
      if I ⊆ J.1 then 1 else 0 := by by_cases hI : I ⊆ J.1 <;> simp [hI, Pi.single_apply]
  simp only [qTilde_def, ← Finset.sum_filter, mmiIneq3, Pi.sub_apply, Pi.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]

/-- 3-party MMI (`mmiIneq3`) is superbalanced. -/
theorem mmi_isSuperbalanced : IsSuperbalanced mmiIneq3 := by
  rw [isSuperbalanced_iff_qTilde_eq_zero]; intro I hcard; rw [qTilde_mmiIneq3_eq]
  simp only [mmiLhs_zero, mmiLhs_one, mmiLhs_two, mmiRhs_zero, mmiRhs_one, mmiRhs_two,
    mmiRhs_three]
  have h : ∀ S : Finset (Fin 3), S.Nonempty → S.card ≤ 2 →
      (if S ⊆ ({0, 1} : Finset (Fin 3)) then (1 : ℤ) else 0) + (if S ⊆ {0, 2} then 1 else 0) +
        (if S ⊆ {1, 2} then 1 else 0) - (if S ⊆ {0} then 1 else 0) - (if S ⊆ {1} then 1 else 0) -
        (if S ⊆ {2} then 1 else 0) - (if S ⊆ {0, 1, 2} then 1 else 0) = 0 := by decide
  exact_mod_cast h I.1 I.2 hcard

/-- Remark on Lemma 4 (L1761): $\tilde{q}_\varnothing = -1 \ne 0$ for 3-party MMI, showing that
$I$ in Lemma 4 must be non-empty ($1 \le |I| \le 2$). -/
theorem qTilde_mmi_empty_ne_zero : qTilde mmiIneq3 ∅ = -1 := by
  rw [qTilde_mmiIneq3_eq]; simp only [Finset.empty_subset, ↓reduceIte]; norm_num

/-! ### 6. Canonical projection, simple zero-lift, and Theorem 5 (`thm:facet`) -/

/-- Trivial zero-lifting preserves superbalance (if and only if). -/
theorem trivialZeroLiftIneq_isSuperbalanced_iff {n : ℕ} (q : SVec n) :
    IsSuperbalanced (trivialZeroLiftIneq q) ↔ IsSuperbalanced q := by
  rw [isSuperbalanced_iff_qTilde_eq_zero, isSuperbalanced_iff_qTilde_eq_zero]
  have hq_lift (I₀ : TermSet n) :
      qTilde (trivialZeroLiftIneq q) (liftTermSet I₀).1 = qTilde q I₀.1 := by
    rw [qTilde_def, sum_termSetSucc_eq_of_last _ fun J hJ ↦ by simp [hJ], qTilde_def]
    exact Finset.sum_congr rfl fun J _ ↦ by simp [liftTermSet_val, Finset.map_subset_map]
  have hlast (I : TermSet (n + 1)) (hI : Fin.last n ∈ I.1) :
      qTilde (trivialZeroLiftIneq q) I.1 = 0 := by
    rw [qTilde_def]; exact Finset.sum_eq_zero fun J _ ↦
      ite_eq_right_iff.mpr fun hs ↦ trivialZeroLiftIneq_eq_zero_of_last_mem q (hs hI)
  refine ⟨fun hsb I₀ hc ↦ (hq_lift I₀).symm.trans (hsb (liftTermSet I₀) (by
    simpa [liftTermSet_val] using hc)), fun hsb I hc ↦ ?_⟩
  rcases (termSetSuccEquiv n).surjective I with ⟨I₀ | I₀ | ⟨⟩, rfl⟩
  · rw [termSetSuccEquiv_inl, hq_lift]; exact hsb I₀ (by simpa [liftTermSet_val] using hc)
  · exact hlast _ (by simp)
  · rw [termSetSuccEquiv_inr_inr]; exact hlast _ (Finset.mem_singleton_self _)

/-- Coordinate projection along $e : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, n$ on
$S$-vectors. -/
def projEmbSVec {k n : ℕ} (e : Fin k ↪ Fin n) : SVec n →ₗ[ℝ] SVec k where
  toFun S I := S ⟨I.1.map e, I.2.map⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation formula for `projEmbSVec`. -/
@[simp] theorem projEmbSVec_apply {k n : ℕ} (e : Fin k ↪ Fin n) (S : SVec n) (I : TermSet k) :
    projEmbSVec e S I = S ⟨I.1.map e, I.2.map⟩ := by rfl

/-- Zero-lifting of $S$-vectors along $e : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, n$. -/
noncomputable def liftEmbSVec {k n : ℕ} (e : Fin k ↪ Fin n) : SVec k →ₗ[ℝ] SVec n := by
  classical exact
    { toFun := fun S₀ J ↦ if h : (J.1.preimage e e.injective.injOn).Nonempty then
        S₀ ⟨J.1.preimage e e.injective.injOn, h⟩ else 0
      map_add' := fun _ _ ↦ by ext J; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext J; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }

/-- Evaluation formula for `liftEmbSVec`. -/
theorem liftEmbSVec_apply {k n : ℕ} (e : Fin k ↪ Fin n) (S₀ : SVec k) (J : TermSet n) :
    liftEmbSVec e S₀ J = if h : (J.1.preimage e e.injective.injOn).Nonempty then
      S₀ ⟨J.1.preimage e e.injective.injOn, h⟩ else 0 := by classical rfl

/-- `projEmbSVec e` is a left inverse to `liftEmbSVec e`. -/
@[simp] theorem projEmbSVec_liftEmbSVec {k n : ℕ} (e : Fin k ↪ Fin n) (S₀ : SVec k) :
    projEmbSVec e (liftEmbSVec e S₀) = S₀ := by
  ext I; rw [projEmbSVec_apply, liftEmbSVec_apply]
  have hpre : (I.1.map e).preimage e e.injective.injOn = I.1 := Finset.preimage_map e I.1
  simp only [hpre.symm ▸ I.2, ↓reduceDIte]; exact congrArg S₀ (Subtype.ext hpre)

private lemma emb_succ_factor {k n : ℕ} (hk : k ≤ n) (e : Fin k ↪ Fin (n + 1)) :
    ∃ (τ : Equiv.Perm (Fin (n + 1))) (e' : Fin k ↪ Fin n),
      e.trans τ.toEmbedding = e'.trans Fin.castSuccEmb := by
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), y ∉ Finset.univ.image e := by
    by_contra h; push Not at h
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr h)
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at hc; omega
  let τ := Equiv.swap y (Fin.last n)
  have hne a : τ (e a) ≠ Fin.last n := fun heq ↦ hy (Finset.mem_image.mpr
    ⟨a, Finset.mem_univ _, (τ.eq_symm_apply.mpr heq).trans (by simp [τ])⟩)
  exact ⟨τ, ⟨fun a ↦ ⟨(τ (e a)).1, by
      have := (τ (e a)).2; have : (τ (e a)).1 ≠ n := fun hv ↦ hne a (Fin.ext hv); omega⟩,
    fun _ _ hab ↦ e.injective (τ.injective (Fin.ext (Fin.mk.inj hab)))⟩,
    Function.Embedding.ext fun _ ↦ Fin.ext rfl⟩

private lemma liftEmbSVec_trans {k m n : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin n)
    (S₀ : SVec k) : liftEmbSVec (e₁.trans e₂) S₀ = liftEmbSVec e₂ (liftEmbSVec e₁ S₀) := by
  classical
  ext J; rw [liftEmbSVec_apply, liftEmbSVec_apply]
  have hpre : J.1.preimage (e₁.trans e₂) (e₁.trans e₂).injective.injOn =
      (J.1.preimage e₂ e₂.injective.injOn).preimage e₁ e₁.injective.injOn := by ext a; simp
  by_cases h2 : (J.1.preimage e₂ e₂.injective.injOn).Nonempty
  · simp only [h2, ↓reduceDIte, liftEmbSVec_apply]
    by_cases h1 : ((J.1.preimage e₂ e₂.injective.injOn).preimage e₁ e₁.injective.injOn).Nonempty
    · simp only [h1, hpre.symm ▸ h1, ↓reduceDIte]; exact congrArg S₀ (Subtype.ext hpre)
    · simp only [h1, show ¬ (J.1.preimage (e₁.trans e₂)
        (e₁.trans e₂).injective.injOn).Nonempty from fun h ↦ h1 (hpre ▸ h), ↓reduceDIte]
  · simp only [h2, ↓reduceDIte, show ¬ (J.1.preimage (e₁.trans e₂)
      (e₁.trans e₂).injective.injOn).Nonempty from fun ⟨a, ha⟩ ↦ h2 ⟨e₁ a, by simpa using ha⟩]

private lemma liftEmbSVec_castSucc {m : ℕ} (S₀ : SVec m) :
    liftEmbSVec Fin.castSuccEmb S₀ = zeroLiftSVec S₀ := by
  ext J; rw [liftEmbSVec_apply, zeroLiftSVec_apply]
  have hpre : J.1.preimage Fin.castSuccEmb (Fin.castSucc_injective m).injOn =
      dropLastFinset J.1 := by ext i; simp [mem_dropLastFinset]
  by_cases h1 : (dropLastFinset J.1).Nonempty
  · simp only [h1, hpre.symm ▸ h1, ↓reduceDIte]; exact congrArg S₀ (Subtype.ext hpre)
  · simp only [h1, show ¬ (J.1.preimage Fin.castSuccEmb (Fin.castSucc_injective m).injOn).Nonempty
      from fun h ↦ h1 (hpre ▸ h), ↓reduceDIte]

private lemma liftEmbSVec_perm {m : ℕ} (π : Equiv.Perm (Fin m)) (S₀ : SVec m) :
    liftEmbSVec π.toEmbedding S₀ = extSymAction (liftPerm π) S₀ := by
  ext J; rw [liftEmbSVec_apply, extSymAction_apply]
  have hpre : J.1.preimage π.toEmbedding π.injective.injOn = J.1.map π⁻¹.toEmbedding := by
    ext i; simp only [Finset.mem_preimage, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hi ↦ ⟨π i, hi, π.symm_apply_apply i⟩, fun ⟨_, hj, hji⟩ ↦ by simpa [← hji] using hj⟩
  simp only [hpre ▸ J.2.map, ↓reduceDIte, liftPerm_inv, extSymTermSet_liftPerm]
  exact congrArg S₀ (Subtype.ext hpre)

private lemma liftEmbSVec_mem_hecCone {k n : ℕ} (e : Fin k ↪ Fin n) {S₀ : SVec k}
    (hS₀ : S₀ ∈ hecCone k) : liftEmbSVec e S₀ ∈ hecCone n := by
  have hkn : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  induction n, hkn using Nat.le_induction with
  | base =>
    let π := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
    rw [show e = π.toEmbedding from Function.Embedding.ext fun _ ↦ rfl, liftEmbSVec_perm]
    exact (extSymAction_mem_hecCone (liftPerm π)).mpr hS₀
  | succ n hk ih =>
    obtain ⟨τ, e', hfac⟩ := emb_succ_factor hk e
    rw [← extSymAction_mem_hecCone (liftPerm τ), ← liftEmbSVec_perm, ← liftEmbSVec_trans, hfac,
      liftEmbSVec_trans, liftEmbSVec_castSucc]
    exact zeroLiftSVec_mem_hecCone (ih e')

private lemma projEmbSVec_mem_hecCone {k n : ℕ} (e : Fin k ↪ Fin n) {S : SVec n}
    (hS : S ∈ hecCone n) : projEmbSVec e S ∈ hecCone k := by
  obtain ⟨S₀, hS₀, hcut⟩ := zeroLift_graph_realization Finset.univ (fun a ↦ {e a})
    (fun _ _ ↦ Finset.singleton_nonempty _) (fun _ _ _ _ hab ↦ by simp [e.injective.ne hab]) hS
  rwa [show S₀ = projEmbSVec e S from by
    ext I; rw [hcut I (Finset.subset_univ _), projEmbSVec_apply]
    exact congrArg S (Subtype.ext (by ext x; simp [liftBlocksTermSet_def, eq_comm]))] at hS₀

/-- Canonical-form restriction of an inequality vector along an embedding
$e : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, n$. -/
def projEmbIneq {k n : ℕ} (e : Fin k ↪ Fin n) (q : SVec n) : SVec k :=
  fun I ↦ q ⟨I.1.map e, I.2.map⟩

/-- Evaluation formula for `projEmbIneq`. -/
@[simp] theorem projEmbIneq_apply {k n : ℕ} (e : Fin k ↪ Fin n) (q : SVec n) (I : TermSet k) :
    projEmbIneq e q I = q ⟨I.1.map e, I.2.map⟩ := by rfl

private lemma sum_termSet_image_map {k n : ℕ} (e : Fin k ↪ Fin n) {K : Finset (Fin n)}
    (hK : K ⊆ Finset.univ.image e) (g : TermSet n → ℝ)
    (hg : ∀ J : TermSet n, ¬ J.1 ⊆ K → g J = 0) :
    (∑ J : TermSet n, g J) = ∑ I : TermSet k, g ⟨I.1.map e, I.2.map⟩ := by
  classical
  let f : TermSet k ↪ TermSet n := ⟨fun I ↦ ⟨I.1.map e, I.2.map⟩, fun _ _ h ↦
    Subtype.ext ((Finset.map_injective e) (congrArg Subtype.val h))⟩
  refine (Finset.sum_subset (Finset.subset_univ _) fun J _ hJnot ↦ ?_).symm.trans
    (Finset.sum_image fun _ _ _ _ h ↦ f.injective h)
  by_contra hnz
  have hJsub : J.1 ⊆ Finset.univ.image e :=
    (by_contra fun hno ↦ hnz (hg J hno) : J.1 ⊆ K).trans hK
  refine hJnot (Finset.mem_image.mpr ⟨⟨J.1.preimage e e.injective.injOn,
    let ⟨_, hjJ⟩ := J.2; let ⟨a, _, ha⟩ := Finset.mem_image.mp (hJsub hjJ)
    ⟨a, by simp [ha, hjJ]⟩⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
  ext x; simp only [Finset.mem_map, Finset.mem_preimage]
  exact ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦
    let ⟨a, _, ha⟩ := Finset.mem_image.mp (hJsub hx); ⟨a, by simp [ha, hx], ha⟩⟩

private lemma dotDual_eq_dotDual_projEmbIneq {k n : ℕ} (e : Fin k ↪ Fin n) {q : SVec n}
    (hsupp : ineqTermSupport q ⊆ Finset.univ.image e) (S : SVec n) :
    dotDual q S = dotDual (projEmbIneq e q) (projEmbSVec e S) := by
  rw [dotDual_apply, sum_termSet_image_map e hsupp _ fun J hJ ↦ by
    simp [eq_zero_of_not_subset_ineqTermSupport hJ], dotDual_apply]; rfl

/-- Canonical-form projection (L1788–1793): if $q$ is a facet of $H_n$ supported on
`Finset.univ.image e`, then its restriction `projEmbIneq e q` is a facet of $H_k$. -/
theorem isFacetIneq_projEmbIneq_of_support_subset {k n : ℕ} (e : Fin k ↪ Fin n) {q : SVec n}
    (hsupp : ineqTermSupport q ⊆ Finset.univ.image e) (hf : IsFacetIneq q) :
    IsFacetIneq (projEmbIneq e q) := by
  let q₀ := projEmbIneq e q; let π := projEmbSVec e
  have hπ_cone (S : SVec n) (hS : S ∈ hecCone n) : π S ∈ hecCone k :=
    projEmbSVec_mem_hecCone e hS
  have hval : IsValidIneq q₀ := fun S₀ hS₀ ↦ by
    have h1 := hf.isValidIneq (liftEmbSVec e S₀) (liftEmbSVec_mem_hecCone e hS₀)
    rwa [dotDual_eq_dotDual_projEmbIneq e hsupp, projEmbSVec_liftEmbSVec] at h1
  let τ := hecCone n ⊓ PointedCone.ofSubmodule (LinearMap.ker (dotDual q))
  refine ⟨hval, PointedCone.isFaceOf_inf_ker hval, fun heq ↦ hf.isFacetOf.ne <|
      le_antisymm inf_le_left fun S hS ↦ ⟨hS, ?_⟩, fun F₀ hF₀ hτ₀F₀ ↦ ?_⟩
  · change dotDual q S = 0; rw [dotDual_eq_dotDual_projEmbIneq e hsupp]
    exact ((SetLike.ext_iff.mp heq (π S)).mpr (hπ_cone S hS)).2
  · let F : PointedCone ℝ (SVec n) :=
      { carrier := { S ∈ hecCone n | π S ∈ F₀ }, zero_mem' := ⟨(hecCone n).zero_mem, by simp⟩
        add_mem' := fun hx hy ↦ ⟨(hecCone n).add_mem hx.1 hy.1, by simp [F₀.add_mem hx.2 hy.2]⟩
        smul_mem' := fun c _ hx ↦ ⟨(hecCone n).smul_mem c.2 hx.1, by
          simpa using F₀.smul_mem c.2 hx.2⟩ }
    have hF_face : F.IsFaceOf (hecCone n) := PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (fun _ h ↦ h.1) fun hx hy hxy ↦ ⟨hx, hF₀.mem_of_add_mem_left (hπ_cone _ hx)
        (hπ_cone _ hy) hxy.2⟩
    have hτ_le_F : τ ≤ F := fun S ⟨hSC, hSq⟩ ↦ ⟨hSC, hτ₀F₀ ⟨hπ_cone S hSC, by
      change dotDual q₀ (π S) = 0; rw [← dotDual_eq_dotDual_projEmbIneq e hsupp]; exact hSq⟩⟩
    rcases hf.isFacetOf.eq_or_eq_of_le hF_face hτ_le_F with hFT | hFC
    · left; refine le_antisymm (fun S₀ hS₀ ↦ ⟨hF₀.le hS₀, ?_⟩) hτ₀F₀
      have hq0 : dotDual q (liftEmbSVec e S₀) = 0 := (Submodule.mem_inf.mp
        ((SetLike.ext_iff.mp hFT (liftEmbSVec e S₀)).mp (show liftEmbSVec e S₀ ∈ hecCone n ∧
          π (liftEmbSVec e S₀) ∈ F₀ from ⟨liftEmbSVec_mem_hecCone e (hF₀.le hS₀),
            by simpa [π] using hS₀⟩))).2
      change dotDual q₀ S₀ = 0
      rwa [dotDual_eq_dotDual_projEmbIneq e hsupp, projEmbSVec_liftEmbSVec] at hq0
    · right; exact le_antisymm hF₀.le fun S₀ hS₀ ↦ (projEmbSVec_liftEmbSVec e S₀) ▸
        (show liftEmbSVec e S₀ ∈ hecCone n ∧ π (liftEmbSVec e S₀) ∈ F₀ from
          (SetLike.ext_iff.mp hFC _).mpr (liftEmbSVec_mem_hecCone e hS₀)).2

/-- Canonical-form restriction preserves superbalance. -/
theorem isSuperbalanced_projEmbIneq_of_support_subset {k n : ℕ} (e : Fin k ↪ Fin n) {q : SVec n}
    (hsupp : ineqTermSupport q ⊆ Finset.univ.image e) (hsb : IsSuperbalanced q) :
    IsSuperbalanced (projEmbIneq e q) := by
  rw [isSuperbalanced_iff_qTilde_eq_zero] at hsb ⊢; intro I₀ hcard
  have h1 : qTilde (projEmbIneq e q) I₀.1 = qTilde q (I₀.1.map e) := by
    rw [qTilde_def, qTilde_def, sum_termSet_image_map e hsupp _ fun J hJ ↦ by
      split_ifs <;> simp [eq_zero_of_not_subset_ineqTermSupport hJ]]
    exact Finset.sum_congr rfl fun J₀ _ ↦ if_congr Finset.map_subset_map.symm rfl rfl
  exact h1.trans (hsb ⟨I₀.1.map e, I₀.2.map⟩ (by simpa using hcard))

/-- Simple zero-lift blocks duplicating terminal `i : Fin m` into `{i.castSucc, Fin.last m}`. -/
def dupBlock {m : ℕ} (i : Fin m) : Fin m → Finset (Fin (m + 1)) :=
  fun j ↦ if j = i then {i.castSucc, Fin.last m} else {j.castSucc}

/-- Value of `dupBlock` at the duplicated terminal. -/
@[simp] theorem dupBlock_self {m : ℕ} (i : Fin m) : dupBlock i i = {i.castSucc, Fin.last m} := by
  simp [dupBlock]

/-- Value of `dupBlock` at another terminal. -/
@[simp] theorem dupBlock_of_ne {m : ℕ} {i j : Fin m} (hji : j ≠ i) :
    dupBlock i j = {j.castSucc} := by simp [dupBlock, hji]

/-- Every block of `dupBlock` is nonempty. -/
theorem dupBlock_nonempty {m : ℕ} (i j : Fin m) : (dupBlock i j).Nonempty := by
  by_cases hji : j = i <;> simp [hji]

/-- The blocks of `dupBlock` are pairwise disjoint. -/
theorem dupBlock_pairwise_disjoint {m : ℕ} (i : Fin m) :
    Pairwise fun a b ↦ Disjoint (dupBlock i a) (dupBlock i b) := fun a b hab ↦ by
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact absurd (ha.trans hb.symm) hab
  · subst ha; simp [hab.symm]
  · subst hb; simp [hab, Fin.castSucc_ne_last a]
  · simp [ha, hb, Fin.castSucc_injective m |>.ne hab]

private lemma mem_dupBlock_castSucc {m : ℕ} (i a j : Fin m) :
    j.castSucc ∈ dupBlock i a ↔ a = j := by
  by_cases hai : a = i <;> simp [hai, Fin.castSucc_ne_last, eq_comm]

private lemma mem_dupBlock_last {m : ℕ} (i a : Fin m) : Fin.last m ∈ dupBlock i a ↔ a = i := by
  by_cases hai : a = i <;> simp [hai, (Fin.castSucc_ne_last _).symm]

private lemma extSymTermSet_swap_last {m : ℕ} (i : Fin m) (I : TermSet m) (j : Fin m) :
    j ∈ (extSymTermSet (Equiv.swap i.castSucc (Fin.last m)) I).1 ↔
      if j = i then i ∈ I.1 else (i ∈ I.1) ≠ (j ∈ I.1) := by
  rw [mem_extSymTermSet_iff]; simp only [Equiv.symm_swap, Equiv.swap_apply_right, liftTermSet_val,
    Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
  by_cases hji : j = i
  · subst hji; simp [Fin.castSucc_ne_last]
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne hji)
      (Fin.castSucc_ne_last j)]; simp [hji]

private lemma liftBlocks_dupBlock_eq {m : ℕ} (i : Fin m) (I : TermSet m) :
    liftBlocksTermSet (dupBlock i) I = (extSymTermSet
      (Equiv.swap i.castSucc.castSucc (Fin.last (m + 1)))
      (liftTermSet (extSymTermSet (Equiv.swap i.castSucc (Fin.last m)) I))).1 := by
  let τ₁ := Equiv.swap i.castSucc (Fin.last m); let A := liftTermSet (extSymTermSet τ₁ I)
  have hAi : i.castSucc ∈ A.1 ↔ i ∈ I.1 := by
    simp [A, τ₁, liftTermSet_val, extSymTermSet_swap_last]
  ext x; rw [extSymTermSet_swap_last i.castSucc A x]; cases x using Fin.lastCases with
  | last =>
    rw [show Fin.last m ∈ liftBlocksTermSet (dupBlock i) I ↔ i ∈ I.1 from by
        simp [liftBlocksTermSet_def, mem_dupBlock_last],
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_ne_last i),
      eq_false (last_notMem_liftTermSet (extSymTermSet τ₁ I)), hAi]; tauto
  | cast j =>
    rw [show j.castSucc ∈ liftBlocksTermSet (dupBlock i) I ↔ j ∈ I.1 from by
      simp [liftBlocksTermSet_def, mem_dupBlock_castSucc]]
    by_cases hji : j = i
    · subst hji; simp [A, τ₁, liftTermSet_val, extSymTermSet_swap_last]
    · simp only [Fin.castSucc_inj, hji, ↓reduceIte, A, τ₁, liftTermSet_val, Finset.mem_map,
        Fin.castSuccEmb_apply, exists_eq_right, extSymTermSet_swap_last]
      by_cases hiI : i ∈ I.1 <;> by_cases hjI : j ∈ I.1 <;> simp [hiI, hjI]

/-- **Simple zero-lift identity (L1800–1805)**: duplicating terminal `i` into
`{i.castSucc, Fin.last m}` equals swapping `i ↔ N`, performing a trivial zero-lift, and swapping
`i` back with the new sink. -/
theorem zeroLiftIneq_dupBlock_eq {m : ℕ} (q : SVec m) (i : Fin m) :
    zeroLiftIneq q (dupBlock i) =
      extSymAction (Equiv.swap i.castSucc.castSucc (Fin.last (m + 1)))
        (trivialZeroLiftIneq (extSymAction (Equiv.swap i.castSucc (Fin.last m)) q)) :=
  dotDual_injective <| LinearMap.ext fun S ↦ by
    rw [dotDual_zeroLiftIneq_of_eq (fun a _ ↦ dupBlock_nonempty i a) _
        (fun I _ ↦ liftBlocks_dupBlock_eq i I), dotDual_extSymAction_left,
      dotDual_trivialZeroLiftIneq, dotDual_extSymAction_left, dotDual_apply]
    simp only [extSymAction_apply, projSVec_apply, inv_inv]

/-- Simple zero-lifting (`dupBlock i`) preserves superbalanced facets. -/
theorem zeroLiftIneq_dupBlock_isSuperbalanced_facet {m : ℕ} {q : SVec m} (hf : IsFacetIneq q)
    (hsb : IsSuperbalanced q) (i : Fin m) :
    IsFacetIneq (zeroLiftIneq q (dupBlock i)) ∧
      IsSuperbalanced (zeroLiftIneq q (dupBlock i)) := by
  rw [zeroLiftIneq_dupBlock_eq]
  exact ⟨(extSymAction_isFacetIneq_iff _ _).mpr (trivialZeroLiftIneq_isFacetIneq
      ((extSymAction_isFacetIneq_iff _ q).mpr hf) (hsb (Equiv.swap i.castSucc (Fin.last m)))).1,
    (extSymAction_isSuperbalanced_iff _ _).mpr ((trivialZeroLiftIneq_isSuperbalanced_iff _).mpr
      ((extSymAction_isSuperbalanced_iff _ q).mpr hsb))⟩

private lemma zeroLiftIneq_eq_sum_all {n m : ℕ} (q : SVec n) (blocks : Fin n → Finset (Fin m))
    (J : TermSet m) :
    zeroLiftIneq q blocks J =
      ∑ I : TermSet n, if liftBlocksTermSet blocks I = J.1 then q I else 0 := by
  rw [zeroLiftIneq_apply]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hsub : I.1 ⊆ ineqTermSupport q <;> simp [hsub, eq_zero_of_not_subset_ineqTermSupport]

private lemma zeroLiftIneq_zeroLiftIneq_of_all {k m n : ℕ} (q : SVec k)
    (f : Fin k → Finset (Fin m)) (g : Fin m → Finset (Fin n)) (hf_ne : ∀ a, (f a).Nonempty) :
    zeroLiftIneq (zeroLiftIneq q f) g = zeroLiftIneq q (fun a ↦ (f a).biUnion g) := by
  classical
  ext J; simp_rw [zeroLiftIneq_eq_sum_all]
  rw [Finset.sum_congr rfl (fun I' _ ↦ show (if liftBlocksTermSet g I' = J.1 then
      ∑ I : TermSet k, if liftBlocksTermSet f I = I'.1 then q I else 0 else 0) =
      ∑ I : TermSet k, if liftBlocksTermSet g I' = J.1 ∧ liftBlocksTermSet f I = I'.1 then q I
        else 0 from by by_cases hg : liftBlocksTermSet g I' = J.1 <;> simp [hg]),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let fI : TermSet m := ⟨liftBlocksTermSet f I,
    liftBlocksTermSet_nonempty_of_subset (fun a _ ↦ hf_ne a) (Finset.subset_univ _)⟩
  rw [Finset.sum_eq_single fI
    (fun I' _ hne ↦ by
      simp [show liftBlocksTermSet f I ≠ I'.1 from fun h ↦ hne (Subtype.ext h.symm)])
    fun h ↦ False.elim (h (Finset.mem_univ _)),
    show liftBlocksTermSet g fI = liftBlocksTermSet (fun a ↦ (f a).biUnion g) I from by
      ext y; simp only [fI, liftBlocksTermSet_def, Finset.mem_biUnion]
      exact ⟨fun ⟨_, ⟨a, ha, hx⟩, hy⟩ ↦ ⟨a, ha, _, hx, hy⟩,
        fun ⟨a, ha, x, hx, hy⟩ ↦ ⟨x, ⟨a, ha, hx⟩, hy⟩⟩]
  exact if_congr (and_iff_left rfl) rfl rfl

private lemma extSymAction_liftPerm_zeroLiftIneq {k m : ℕ} (q : SVec k)
    (blocks : Fin k → Finset (Fin m)) (hne : ∀ a, (blocks a).Nonempty) (π : Equiv.Perm (Fin m)) :
    extSymAction (liftPerm π) (zeroLiftIneq q blocks) =
      zeroLiftIneq q (fun a ↦ (blocks a).map π.toEmbedding) :=
  dotDual_injective <| LinearMap.ext fun S ↦ by
    rw [dotDual_extSymAction_left, liftPerm_inv, dotDual_zeroLiftIneq blocks fun a _ ↦ hne a,
      dotDual_zeroLiftIneq (fun a ↦ (blocks a).map π.toEmbedding) fun a _ ↦ (hne a).map]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.1 ⊆ ineqTermSupport q
    · simp only [hI, ↓reduceDIte, extSymAction_apply, liftPerm_inv, inv_inv,
        extSymTermSet_liftPerm]; congr 2; ext x; simp [liftBlocksTermSet_def]
    · simp [hI]

private lemma inj_choose_of_disjoint {k m : ℕ} {b : Fin k → Finset (Fin m)}
    (hne : ∀ a, (b a).Nonempty) (hdisj : Pairwise fun x y ↦ Disjoint (b x) (b y)) :
    Function.Injective fun a ↦ (hne a).choose := fun a c hac ↦ by
  by_contra hne_ac; have hc := (hne c).choose_spec; dsimp only at hac; rw [← hac] at hc
  exact Finset.disjoint_left.mp (hdisj hne_ac) (hne a).choose_spec hc

private lemma zeroLiftIneq_isSuperbalanced_facet_of_all {k m : ℕ} {q : SVec k}
    (hf : IsFacetIneq q) (hsb : IsSuperbalanced q) (blocks : Fin k → Finset (Fin m))
    (hne : ∀ a, (blocks a).Nonempty) (hdisj : Pairwise fun a b ↦ Disjoint (blocks a) (blocks b)) :
    IsFacetIneq (zeroLiftIneq q blocks) ∧ IsSuperbalanced (zeroLiftIneq q blocks) := by
  have hkm : k ≤ m := by simpa [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (inj_choose_of_disjoint hne hdisj)
  induction m, hkm using Nat.le_induction with
  | base =>
    have hbij := Finite.injective_iff_bijective.mp (inj_choose_of_disjoint hne hdisj)
    let π := Equiv.ofBijective (fun a ↦ (hne a).choose) hbij
    have hblocks : blocks = fun a ↦ ({a} : Finset (Fin k)).map π.toEmbedding := funext fun a ↦
      Finset.ext fun x ↦ by
        simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, exists_eq_left]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (hne a).choose_spec⟩
        obtain ⟨b, hb⟩ := hbij.2 x
        exact (eq_or_ne b a).elim (· ▸ hb) fun hne_ba ↦ False.elim (Finset.disjoint_left.mp
          (hdisj hne_ba) (hne b).choose_spec ((by dsimp only [π] at hb; exact hb.symm) ▸ hx))
    rw [hblocks, ← extSymAction_liftPerm_zeroLiftIneq q (fun a ↦ {a})
        (fun _ ↦ Finset.singleton_nonempty _) π,
      show zeroLiftIneq q (fun a ↦ {a}) = q from dotDual_injective <| LinearMap.ext fun S ↦ by
        rw [dotDual_zeroLiftIneq_of_eq (fun _ _ ↦ Finset.singleton_nonempty _) id
          (fun _ _ ↦ by ext x; simp [liftBlocksTermSet_def]), dotDual_apply]; rfl,
      extSymAction_isFacetIneq_iff, extSymAction_isSuperbalanced_iff]; exact ⟨hf, hsb⟩
  | succ m hkm ih =>
    have hdisj_map (π : Equiv.Perm (Fin (m + 1))) {a b} (hab : a ≠ b) :
        Disjoint ((blocks a).map π.toEmbedding) ((blocks b).map π.toEmbedding) :=
      Finset.disjoint_left.mpr fun _ ha hb ↦ by
        obtain ⟨_, hxa, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨_, hxb, hxy⟩ := Finset.mem_map.mp hb
        exact Finset.disjoint_left.mp (hdisj hab) hxa (π.injective hxy.symm ▸ hxb)
    have hstep (π : Equiv.Perm (Fin (m + 1))) (step : Fin m → Finset (Fin (m + 1)))
        (hne₀ : ∀ a, (dropLastFinset ((blocks a).map π.toEmbedding)).Nonempty)
        (hbi : ∀ a, (blocks a).map π.toEmbedding =
          (dropLastFinset ((blocks a).map π.toEmbedding)).biUnion step)
        (hpres : ∀ q₀, IsFacetIneq q₀ → IsSuperbalanced q₀ →
          IsFacetIneq (zeroLiftIneq q₀ step) ∧ IsSuperbalanced (zeroLiftIneq q₀ step)) :
        IsFacetIneq (zeroLiftIneq q blocks) ∧ IsSuperbalanced (zeroLiftIneq q blocks) := by
      let blocks₀ a := dropLastFinset ((blocks a).map π.toEmbedding)
      have hih := ih blocks₀ hne₀ fun a b hab ↦ Finset.disjoint_left.mpr fun _ ha hb ↦
        Finset.disjoint_left.mp (hdisj_map π hab)
          ((mem_dropLastFinset _ _).mp ha) ((mem_dropLastFinset _ _).mp hb)
      rw [← extSymAction_isFacetIneq_iff (liftPerm π),
        ← extSymAction_isSuperbalanced_iff (liftPerm π),
        extSymAction_liftPerm_zeroLiftIneq q blocks hne π, funext hbi,
        ← zeroLiftIneq_zeroLiftIneq_of_all q blocks₀ step hne₀]; exact hpres _ hih.1 hih.2
    by_cases hex_free : ∃ y : Fin (m + 1), ∀ a : Fin k, y ∉ blocks a
    · obtain ⟨y, hy⟩ := hex_free; let π := Equiv.swap y (Fin.last m)
      have hnl₁ a : Fin.last m ∉ (blocks a).map π.toEmbedding := fun hm ↦
        let ⟨x, hx, hxe⟩ := Finset.mem_map.mp hm
        hy a ((by simpa [π] using congrArg π hxe : x = y) ▸ hx)
      refine hstep π (fun j ↦ {j.castSucc}) (fun a ↦ let ⟨z, hz⟩ := hne a
        let ⟨j, hj⟩ := castSucc_eq_of_ne_last fun he ↦
          hnl₁ a (he ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩)
        ⟨j, (mem_dropLastFinset _ _).mpr (hj ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩)⟩)
        (fun a ↦ by ext x; cases x using Fin.lastCases with
          | last => simpa [(Fin.castSucc_ne_last _).symm] using hnl₁ a
          | cast j => simp [mem_dropLastFinset])
        fun q₀ hf₀ hsb₀ ↦ by rw [← trivialZeroLiftIneq_eq_zeroLiftIneq]; exact
          ⟨(trivialZeroLiftIneq_isFacetIneq hf₀ (extSymAction_one q₀ ▸ hsb₀ 1)).1,
            (trivialZeroLiftIneq_isSuperbalanced_iff _).mpr hsb₀⟩
    · push Not at hex_free
      obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k, 1 < (blocks a₀).card := by
        by_contra hall; push Not at hall
        have hc := congrArg Finset.card <| Finset.eq_univ_iff_forall.mpr fun y ↦
          let ⟨a, ha⟩ := hex_free y; Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ha⟩
        rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab), Finset.card_univ,
          Fintype.card_fin] at hc
        have : m + 1 ≤ k := hc ▸ (Finset.sum_le_sum fun a _ ↦ hall a).trans (by simp); omega
      obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp ha₀
      let π := Equiv.swap z (Fin.last m)
      obtain ⟨i₀, hi₀_eq⟩ := castSucc_eq_of_ne_last fun heq ↦
        hyz (π.injective (heq.trans (Equiv.swap_apply_left z (Fin.last m)).symm))
      let blocks₁ a := (blocks a).map π.toEmbedding; let blocks₀ a := dropLastFinset (blocks₁ a)
      have hlast : Fin.last m ∈ blocks₁ a₀ :=
        Finset.mem_map.mpr ⟨z, hz, Equiv.swap_apply_left _ _⟩
      have hi₀ : i₀ ∈ blocks₀ a₀ :=
        (mem_dropLastFinset _ _).mpr (hi₀_eq.symm ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      refine hstep π (dupBlock i₀) (fun a ↦ (eq_or_ne a a₀).elim (· ▸ ⟨i₀, hi₀⟩) fun ha ↦
        let ⟨w, hw⟩ := hne a; let ⟨j, hj⟩ := castSucc_eq_of_ne_last fun he ↦
          Finset.disjoint_left.mp (hdisj_map π ha) (Finset.mem_map.mpr ⟨w, hw, he⟩) hlast
        ⟨j, (mem_dropLastFinset _ _).mpr (hj ▸ Finset.mem_map.mpr ⟨w, hw, rfl⟩)⟩)
        (fun a ↦ by ext x; change x ∈ blocks₁ a ↔ _; cases x using Fin.lastCases with
          | last =>
            simp only [Finset.mem_biUnion, mem_dupBlock_last, exists_eq_right]
            exact (eq_or_ne a a₀).elim (· ▸ iff_of_true hlast hi₀) fun ha ↦ iff_of_false
              (fun hx ↦ Finset.disjoint_left.mp (hdisj_map π ha) hx hlast) fun hi ↦
              Finset.disjoint_left.mp (hdisj_map π ha)
                ((mem_dropLastFinset _ _).mp hi) ((mem_dropLastFinset _ _).mp hi₀)
          | cast j => simp [mem_dupBlock_castSucc, mem_dropLastFinset, blocks₁])
        fun q₀ hf₀ hsb₀ ↦ zeroLiftIneq_dupBlock_isSuperbalanced_facet hf₀ hsb₀ i₀

/-- **Theorem 5 (`thm:facet`)**: Any zero-lift of a superbalanced facet of $H_n$ along
nonempty pairwise disjoint blocks on its terminal support is a superbalanced facet of $H_m$. -/
theorem zeroLiftIneq_isSuperbalanced_facet {n m : ℕ} {q : SVec n} (hf : IsFacetIneq q)
    (hsb : IsSuperbalanced q) (blocks : Fin n → Finset (Fin m))
    (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty)
    (hdisj : Set.Pairwise (ineqTermSupport q : Set (Fin n)) fun i j ↦
      Disjoint (blocks i) (blocks j)) :
    IsFacetIneq (zeroLiftIneq q blocks) ∧ IsSuperbalanced (zeroLiftIneq q blocks) := by
  let e := ((ineqTermSupport q).orderEmbOfFin rfl).toEmbedding
  have he_mem (a) : e a ∈ ineqTermSupport q := Finset.orderEmbOfFin_mem _ rfl a
  have hsupp : ineqTermSupport q ⊆ Finset.univ.image e := fun x hx ↦
    let ⟨a, ha⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin _ rfl).symm.subset
      (Finset.mem_coe.mpr hx))
    Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  rw [show zeroLiftIneq q blocks = zeroLiftIneq (projEmbIneq e q) (blocks ∘ e) from by
    ext J; simp_rw [zeroLiftIneq_eq_sum_all]
    rw [sum_termSet_image_map e hsupp _ fun _ hI ↦ by
      simp [eq_zero_of_not_subset_ineqTermSupport hI]]
    refine Finset.sum_congr rfl fun I₀ _ ↦ if_congr (iff_of_eq (congrArg (· = J.1) (by
      ext y; simp [liftBlocksTermSet_def]))) rfl rfl]
  exact zeroLiftIneq_isSuperbalanced_facet_of_all
    (isFacetIneq_projEmbIneq_of_support_subset e hsupp hf)
    (isSuperbalanced_projEmbIneq_of_support_subset e hsupp hsb) (blocks ∘ e)
    (fun a ↦ hne (e a) (he_mem a)) fun _ _ hab ↦ hdisj (he_mem _) (he_mem _) (e.injective.ne hab)

/-- Specialization of Theorem 5 (`thm:facet`) to lifting from $H_n$ to $H_{n+1}$. -/
theorem zeroLiftIneq_succ_isSuperbalanced_facet {n : ℕ} {q : SVec n} (hf : IsFacetIneq q)
    (hsb : IsSuperbalanced q) (blocks : Fin n → Finset (Fin (n + 1)))
    (hne : ∀ i ∈ ineqTermSupport q, (blocks i).Nonempty)
    (hdisj : Set.Pairwise (ineqTermSupport q : Set (Fin n)) fun i j ↦
      Disjoint (blocks i) (blocks j)) :
    IsFacetIneq (zeroLiftIneq q blocks) ∧ IsSuperbalanced (zeroLiftIneq q blocks) :=
  zeroLiftIneq_isSuperbalanced_facet hf hsb blocks hne hdisj

end Papers.arxiv_2102_07535
