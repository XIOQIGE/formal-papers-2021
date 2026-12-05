module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Multivalued Operators, Convex Subdifferentials, and Clarke Calculus on Normed Spaces

This module formalizes the foundational definitions and properties of multivalued operators,
convex subdifferentials, and Clarke generalized gradients on real normed spaces from
`arXiv:2106.05136v1` (Section 2.2, lines 240–286).

1. **Multivalued operator classes**: domain, graph, monotonicity, maximal monotonicity (graph
   inclusion and Minty compatibility), boundedness, coercivity, finite-dimensional norm-to-weak
   upper semicontinuity, pseudomonotonicity, linear maximal monotone operators on submodules
   (Minty criterion, domain density, graph closedness, and adjoint positivity), and
   `L`-pseudomonotonicity.
2. **Convex subdifferentials and Clarke calculus**: monotonicity of `convexSubdiff` on normed
   spaces and maximal monotonicity on Hilbert spaces, collected properties `(a)–(d)` of
   `TauCeti.clarkeDirDeriv` and `TauCeti.clarkeSubdiff` for locally Lipschitz functionals
   (including weak-$^*$ compactness, sequential norm-to-weak-$^*$ graph closedness, and
   finite-dimensional weak upper semicontinuity), continuous linear pullback rules, and Clarke
   regularity of convex locally Lipschitz functionals.

## Main declarations

* `Papers.arxiv_2106_05136.MultivaluedOp`, `Papers.arxiv_2106_05136.opDomain`,
  `Papers.arxiv_2106_05136.opGraph`,
  `Papers.arxiv_2106_05136.IsMonotoneOp`, `Papers.arxiv_2106_05136.IsMaximalMonotoneOp`,
  `Papers.arxiv_2106_05136.isMaximalMonotoneOp_iff`,
  `Papers.arxiv_2106_05136.IsBoundedMultivaluedOp`,
  `Papers.arxiv_2106_05136.IsCoerciveOp`, `Papers.arxiv_2106_05136.IsFiniteDimWeakUSCOp`,
  `Papers.arxiv_2106_05136.IsPseudomonotoneOp`, `Papers.arxiv_2106_05136.linearSubmoduleOp`,
  `Papers.arxiv_2106_05136.isMaximalMonotoneOp_linearSubmoduleOp_of_minty`,
  `Papers.arxiv_2106_05136.dense_of_isMaximalMonotoneOp_linearSubmoduleOp`,
  `Papers.arxiv_2106_05136.isClosed_opGraph_linearSubmoduleOp`,
  `Papers.arxiv_2106_05136.nonneg_apply_of_isMaximalMonotoneOp_linearSubmoduleOp`,
  `Papers.arxiv_2106_05136.IsLPseudomonotoneOp`.
* `Papers.arxiv_2106_05136.convexSubdiff`, `Papers.arxiv_2106_05136.isMonotoneOp_convexSubdiff`,
  `Papers.arxiv_2106_05136.isMaximalMonotoneOp_convexSubdiff`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_smul_pos_of_locallyLipschitz`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_add_le_of_locallyLipschitz`,
  `Papers.arxiv_2106_05136.exists_pos_lipschitz_bound_clarkeDirDeriv`,
  `Papers.arxiv_2106_05136.upperSemicontinuous_clarkeDirDeriv`,
  `Papers.arxiv_2106_05136.isCompact_toWeakDual_clarkeSubdiff`,
  `Papers.arxiv_2106_05136.mem_clarkeSubdiff_of_tendsto_weakDual`,
  `Papers.arxiv_2106_05136.isFiniteDimWeakUSCOp_clarkeSubdiff`,
  `Papers.arxiv_2106_05136.isFiniteDimWeakUSCOp_add_clarkeSubdiff_translate`,
  `Papers.arxiv_2106_05136.isGreatest_eval_clarkeSubdiff_of_locallyLipschitz`,
  `Papers.arxiv_2106_05136.locallyLipschitz_comp_continuousLinearMap`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_comp_continuousLinearMap_le`,
  `Papers.arxiv_2106_05136.clarkeSubdiff_comp_continuousLinearMap_subset`,
  `Papers.arxiv_2106_05136.IsClarkeRegularAt`, `Papers.arxiv_2106_05136.IsClarkeRegular`,
  `Papers.arxiv_2106_05136.isClarkeRegular_of_convex`,
  `Papers.arxiv_2106_05136.clarkeSubdiff_eq_convexSubdiff_of_convex`.

## Source correspondence

Read against `arXiv:2106.05136v1`, Section 2.2 (lines 240–286):

* Multivalued operator definitions, monotonicity, maximal monotonicity, pseudomonotonicity,
  `L`-pseudomonotonicity, and coercivity (lines 240–253): `MultivaluedOp`, `opDomain`,
  `opGraph`, `IsMonotoneOp`, `IsMaximalMonotoneOp`, `IsBoundedMultivaluedOp`, `IsCoerciveOp`,
  `IsFiniteDimWeakUSCOp`, `IsPseudomonotoneOp`, `linearSubmoduleOp`, `IsLPseudomonotoneOp`.
* Convex subdifferential and maximal monotonicity (lines 255–259): `convexSubdiff`,
  `isMonotoneOp_convexSubdiff`, `isMaximalMonotoneOp_convexSubdiff`.
* Collected Clarke generalized directional derivative and gradient properties `(a)–(d)`, linear
  composition, and Clarke regularity (lines 260–286):
  `clarkeDirDeriv_smul_pos_of_locallyLipschitz`, `clarkeDirDeriv_add_le_of_locallyLipschitz`,
  `exists_pos_lipschitz_bound_clarkeDirDeriv`, `upperSemicontinuous_clarkeDirDeriv`,
  `isCompact_toWeakDual_clarkeSubdiff`, `mem_clarkeSubdiff_of_tendsto_weakDual`,
  `isFiniteDimWeakUSCOp_clarkeSubdiff`, `isGreatest_eval_clarkeSubdiff_of_locallyLipschitz`,
  `clarkeDirDeriv_comp_continuousLinearMap_le`, `clarkeSubdiff_comp_continuousLinearMap_subset`,
  `IsClarkeRegularAt`, `IsClarkeRegular`, `isClarkeRegular_of_convex`.

## Formalization Notes

Formalization notes:

* In the convex subdifferential formula (line 257), the inequality is written in additive
  extended-real form `f u + uStar (v - u) ≤ f v` with explicit finiteness `f u ≠ ⊥ ∧ f u ≠ ⊤`
  so that subdifferentials are empty outside the effective domain.
-/

public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_05136
/-! ### Multivalued operators, monotonicity, pseudomonotonicity, and `L`-pseudomonotonicity -/

section MultivaluedOperators

/-- A multivalued operator from a real seminormed space `E` into subsets of its continuous dual
`StrongDual ℝ E`. -/
abbrev MultivaluedOp (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → Set (StrongDual ℝ E)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The effective domain `{u : E | (A u).Nonempty}` of a multivalued operator `A`. -/
@[expose] def opDomain (A : MultivaluedOp E) : Set E :=
  {u : E | (A u).Nonempty}

/-- Definitional formula for `opDomain`. -/
theorem opDomain_def (A : MultivaluedOp E) :
    opDomain A = {u : E | (A u).Nonempty} := rfl

@[simp, grind =]
theorem mem_opDomain_iff {A : MultivaluedOp E} {u : E} :
    u ∈ opDomain A ↔ (A u).Nonempty := Iff.rfl

/-- The graph `{p : E × StrongDual ℝ E | p.2 ∈ A p.1}` of a multivalued operator `A`. -/
@[expose] def opGraph (A : MultivaluedOp E) : Set (E × StrongDual ℝ E) :=
  {p : E × StrongDual ℝ E | p.2 ∈ A p.1}

/-- Definitional formula for `opGraph`. -/
theorem opGraph_def (A : MultivaluedOp E) :
    opGraph A = {p : E × StrongDual ℝ E | p.2 ∈ A p.1} := rfl

@[simp, grind =]
theorem mem_opGraph_iff {A : MultivaluedOp E} {p : E × StrongDual ℝ E} :
    p ∈ opGraph A ↔ p.2 ∈ A p.1 := Iff.rfl

/-- A multivalued operator `A : E → Set (StrongDual ℝ E)` is monotone if
`0 ≤ (uStar - vStar) (u - v)` for all `uStar ∈ A u` and `vStar ∈ A v`. -/
@[expose] def IsMonotoneOp (A : MultivaluedOp E) : Prop :=
  ∀ ⦃u v : E⦄ ⦃uStar vStar : StrongDual ℝ E⦄,
    uStar ∈ A u → vStar ∈ A v → 0 ≤ (uStar - vStar) (u - v)

/-- Definitional characterization of `IsMonotoneOp`. -/
theorem isMonotoneOp_def (A : MultivaluedOp E) :
    IsMonotoneOp A ↔
      ∀ ⦃u v : E⦄ ⦃uStar vStar : StrongDual ℝ E⦄,
        uStar ∈ A u → vStar ∈ A v → 0 ≤ (uStar - vStar) (u - v) := Iff.rfl

/-- A multivalued operator `A` is maximal monotone if it is monotone and its graph is maximal
under inclusion among graphs of monotone multivalued operators. -/
@[expose] def IsMaximalMonotoneOp (A : MultivaluedOp E) : Prop :=
  IsMonotoneOp A ∧ ∀ B : MultivaluedOp E, IsMonotoneOp B → opGraph A ⊆ opGraph B →
    opGraph A = opGraph B

/-- Definitional characterization of `IsMaximalMonotoneOp`. -/
theorem isMaximalMonotoneOp_def (A : MultivaluedOp E) :
    IsMaximalMonotoneOp A ↔
      IsMonotoneOp A ∧ ∀ B : MultivaluedOp E, IsMonotoneOp B → opGraph A ⊆ opGraph B →
        opGraph A = opGraph B := Iff.rfl

/-- Pointwise Minty compatibility characterization of maximal monotonicity: `A` is maximal
monotone if and only if `A` is monotone and every pair `(u, uStar)` satisfying
`0 ≤ (vStar - uStar) (v - u)` against all `vStar ∈ A v` belongs to the graph of `A`. -/
theorem isMaximalMonotoneOp_iff {A : MultivaluedOp E} :
    IsMaximalMonotoneOp A ↔
      IsMonotoneOp A ∧ ∀ (u : E) (uStar : StrongDual ℝ E),
        (∀ ⦃v : E⦄ ⦃vStar : StrongDual ℝ E⦄, vStar ∈ A v → 0 ≤ (vStar - uStar) (v - u)) →
        uStar ∈ A u := by
  constructor
  · rintro ⟨hmono, hmax⟩
    refine ⟨hmono, fun u uStar hcompat ↦ ?_⟩
    let B : MultivaluedOp E := fun x ↦ A x ∪ {ξ | x = u ∧ ξ = uStar}
    have hBmono : IsMonotoneOp B := by
      rintro x y xStar yStar (hx | ⟨rfl, rfl⟩) (hy | ⟨rfl, rfl⟩)
      · exact hmono hx hy
      · exact hcompat hx
      · have h := hcompat hy
        have heq : (xStar - yStar) (x - y) = (yStar - xStar) (y - x) := by
          simp only [sub_apply, map_sub]; ring
        linarith
      · simp
    have hsub : opGraph A ⊆ opGraph B := fun p hp ↦ Or.inl hp
    have heq := hmax B hBmono hsub
    have hmem : (u, uStar) ∈ opGraph B := Or.inr ⟨rfl, rfl⟩
    rw [← heq] at hmem
    exact hmem
  · rintro ⟨hmono, hpt⟩
    refine ⟨hmono, fun B hBmono hsub ↦ Subset.antisymm hsub ?_⟩
    rintro ⟨u, uStar⟩ huB
    exact hpt u uStar fun v vStar hvA ↦ hBmono (@hsub (v, vStar) hvA) huB

/-- Every maximal monotone multivalued operator has a norm-closed graph in
`E × StrongDual ℝ E`. -/
theorem isClosed_opGraph_of_isMaximalMonotoneOp {A : MultivaluedOp E}
    (hA : IsMaximalMonotoneOp A) : IsClosed (opGraph A) := by
  obtain ⟨hmono, hpt⟩ := isMaximalMonotoneOp_iff.mp hA
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  refine hpt q.1 q.2 fun v vStar hvA ↦ ?_
  have hcont : Continuous (fun z : E × StrongDual ℝ E ↦ (vStar - z.2) (v - z.1)) := by
    have hpair : Continuous (fun z : E × StrongDual ℝ E ↦ (vStar - z.2, v - z.1)) :=
      (continuous_const.sub continuous_snd).prodMk (continuous_const.sub continuous_fst)
    exact isBoundedBilinearMap_apply.continuous.comp hpair
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall fun n ↦ hmono hvA (hp n))

/-- A multivalued operator `A` is bounded if it maps bounded subsets of `E` into bounded subsets
of `StrongDual ℝ E`. -/
@[expose] def IsBoundedMultivaluedOp (A : MultivaluedOp E) : Prop :=
  ∀ B : Set E, IsBounded B → IsBounded (⋃ u ∈ B, A u)

/-- Definitional characterization of `IsBoundedMultivaluedOp`. -/
theorem isBoundedMultivaluedOp_def (A : MultivaluedOp E) :
    IsBoundedMultivaluedOp A ↔ ∀ B : Set E, IsBounded B → IsBounded (⋃ u ∈ B, A u) := Iff.rfl

/-- For a bounded multivalued operator `A` and any bounded set `B ⊆ E`, there is a uniform
nonnegative dual-norm bound on `⋃ u ∈ B, A u`. -/
theorem IsBoundedMultivaluedOp.exists_norm_le {A : MultivaluedOp E} (hA : IsBoundedMultivaluedOp A)
    {B : Set E} (hB : IsBounded B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ B, ∀ uStar ∈ A u, ‖uStar‖ ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hA B hB)
  exact ⟨max C 0, le_max_right C 0, fun u hu uStar huStar ↦
    (hC uStar (mem_biUnion hu huStar)).trans (le_max_left C 0)⟩

/-- A multivalued operator `A` is coercive if there exists `c : ℝ → ℝ` with `c(r) → +∞` as
`r → +∞` such that `c ‖u‖ * ‖u‖ ≤ uStar u` for every `u : E` and `uStar ∈ A u`. -/
@[expose] def IsCoerciveOp (A : MultivaluedOp E) : Prop :=
  ∃ c : ℝ → ℝ, Tendsto c atTop atTop ∧ ∀ u : E, ∀ uStar ∈ A u, c ‖u‖ * ‖u‖ ≤ uStar u

/-- Definitional characterization of `IsCoerciveOp`. -/
theorem isCoerciveOp_def (A : MultivaluedOp E) :
    IsCoerciveOp A ↔
      ∃ c : ℝ → ℝ, Tendsto c atTop atTop ∧ ∀ u : E, ∀ uStar ∈ A u, c ‖u‖ * ‖u‖ ≤ uStar u :=
  Iff.rfl

/-- On a reflexive seminormed space, the weak topology `WeakSpace ℝ (StrongDual ℝ E)` and the
weak-$^*$ topology `WeakDual ℝ E` on `StrongDual ℝ E` are canonically isomorphic via a
continuous linear equivalence. -/
@[expose] def weakSpaceStrongDualEquivWeakDual
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    WeakSpace ℝ (StrongDual ℝ E) ≃L[ℝ] WeakDual ℝ E :=
  { toLinearEquiv := (toWeakSpace ℝ (StrongDual ℝ E)).symm.trans StrongDual.toWeakDual
    continuous_toFun := WeakBilin.continuous_of_continuous_eval _ fun x ↦
      WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)).flip
        (NormedSpace.inclusionInDoubleDual ℝ E x)
    continuous_invFun := WeakBilin.continuous_of_continuous_eval _ fun Φ ↦ by
      obtain ⟨x, rfl⟩ := hE Φ
      exact WeakDual.eval_continuous x }

@[simp]
theorem weakSpaceStrongDualEquivWeakDual_toWeakSpace
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (ξ : StrongDual ℝ E) :
    weakSpaceStrongDualEquivWeakDual hE (toWeakSpace ℝ (StrongDual ℝ E) ξ) =
      StrongDual.toWeakDual ξ :=
  congrArg StrongDual.toWeakDual ((toWeakSpace ℝ (StrongDual ℝ E)).symm_apply_apply ξ)

@[simp]
theorem weakSpaceStrongDualEquivWeakDual_symm_toWeakDual
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (ξ : StrongDual ℝ E) :
    (weakSpaceStrongDualEquivWeakDual hE).symm (StrongDual.toWeakDual ξ) =
      toWeakSpace ℝ (StrongDual ℝ E) ξ :=
  congrArg (toWeakSpace ℝ (StrongDual ℝ E)) (StrongDual.toWeakDual.symm_apply_apply ξ)

/-- When `NormedSpace.inclusionInDoubleDual ℝ E` is surjective, `toWeakSpace ℝ (StrongDual ℝ E)`
and `StrongDual.toWeakDual` induce the exact same topology on `StrongDual ℝ E`. -/
theorem induced_toWeakSpace_strongDual_eq_induced_toWeakDual
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    TopologicalSpace.induced (toWeakSpace ℝ (StrongDual ℝ E)) inferInstance =
      TopologicalSpace.induced StrongDual.toWeakDual inferInstance := by
  ext s
  simp only [isOpen_induced_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨(weakSpaceStrongDualEquivWeakDual hE).symm ⁻¹' W,
      hW.preimage (weakSpaceStrongDualEquivWeakDual hE).symm.continuous, ?_⟩
    ext ξ; simp
  · rintro ⟨V, hV, rfl⟩
    refine ⟨weakSpaceStrongDualEquivWeakDual hE ⁻¹' V,
      hV.preimage (weakSpaceStrongDualEquivWeakDual hE).continuous, ?_⟩
    ext ξ; simp

/-- A multivalued operator `A` is upper semicontinuous from every finite-dimensional subspace of
`E` into `StrongDual ℝ E` endowed with its weak topology `WeakSpace ℝ (StrongDual ℝ E)`. -/
@[expose] def IsFiniteDimWeakUSCOp (A : MultivaluedOp E) : Prop :=
  ∀ (F : Submodule ℝ E) [FiniteDimensional ℝ F] (W : Set (WeakSpace ℝ (StrongDual ℝ E))),
    IsOpen W → IsOpen {x : F | A (x : E) ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W}

/-- Definitional characterization of `IsFiniteDimWeakUSCOp`. -/
theorem isFiniteDimWeakUSCOp_def (A : MultivaluedOp E) :
    IsFiniteDimWeakUSCOp A ↔
      ∀ (F : Submodule ℝ E) [FiniteDimensional ℝ F] (W : Set (WeakSpace ℝ (StrongDual ℝ E))),
        IsOpen W → IsOpen {x : F | A (x : E) ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W} := Iff.rfl

/-- On a reflexive space, `IsFiniteDimWeakUSCOp A` is equivalent to upper semicontinuity from
finite-dimensional subspaces into `WeakDual ℝ E`. -/
theorem isFiniteDimWeakUSCOp_iff_toWeakDual
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {A : MultivaluedOp E} :
    IsFiniteDimWeakUSCOp A ↔
      ∀ (F : Submodule ℝ E) [FiniteDimensional ℝ F] (W : Set (WeakDual ℝ E)),
        IsOpen W → IsOpen {x : F | A (x : E) ⊆ StrongDual.toWeakDual ⁻¹' W} := by
  have hpre1 (W : Set (WeakDual ℝ E)) :
      StrongDual.toWeakDual ⁻¹' W =
        toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' (weakSpaceStrongDualEquivWeakDual hE ⁻¹' W) := by
    ext ξ; simp
  have hpre2 (W : Set (WeakSpace ℝ (StrongDual ℝ E))) :
      toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W =
        StrongDual.toWeakDual ⁻¹' ((weakSpaceStrongDualEquivWeakDual hE).symm ⁻¹' W) := by
    ext ξ; simp
  constructor
  · intro hA F _ W hW
    rw [hpre1 W]
    exact hA F (weakSpaceStrongDualEquivWeakDual hE ⁻¹' W)
      (hW.preimage (weakSpaceStrongDualEquivWeakDual hE).continuous)
  · intro hA F _ W hW
    rw [hpre2 W]
    exact hA F ((weakSpaceStrongDualEquivWeakDual hE).symm ⁻¹' W)
      (hW.preimage (weakSpaceStrongDualEquivWeakDual hE).symm.continuous)

/-- A multivalued operator `A : E → Set (StrongDual ℝ E)` is pseudomonotone if:
(a) each `A u` is nonempty, norm-closed, and convex;
(b) `A` is upper semicontinuous from every finite-dimensional subspace into the weak topology of
`StrongDual ℝ E`; and
(c) whenever `u_n ⇀ u₀` weakly in `E`, `uStar_n ∈ A (u_n)`, and
`limsup (uStar_n (u_n - u₀)) ≤ 0` in `EReal`, for every `v : E` there exists `vStar ∈ A u₀` with
`vStar (u₀ - v) ≤ liminf (uStar_n (u_n - v))` in `EReal`. -/
@[expose] def IsPseudomonotoneOp (A : MultivaluedOp E) : Prop :=
  (∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u)) ∧
  IsFiniteDimWeakUSCOp A ∧
  ∀ (u : ℕ → E) (uStar : ℕ → StrongDual ℝ E) (u₀ : E),
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)) →
    (∀ n, uStar n ∈ A (u n)) →
    Filter.limsup (fun n ↦ (((uStar n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
    ∀ v : E, ∃ vStar ∈ A u₀,
      ((vStar (u₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (((uStar n) (u n - v) : ℝ) : EReal)) atTop

/-- Definitional characterization of `IsPseudomonotoneOp`. -/
theorem isPseudomonotoneOp_def (A : MultivaluedOp E) :
    IsPseudomonotoneOp A ↔
      (∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u)) ∧
      IsFiniteDimWeakUSCOp A ∧
      ∀ (u : ℕ → E) (uStar : ℕ → StrongDual ℝ E) (u₀ : E),
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)) →
        (∀ n, uStar n ∈ A (u n)) →
        Filter.limsup (fun n ↦ (((uStar n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
        ∀ v : E, ∃ vStar ∈ A u₀,
          ((vStar (u₀ - v) : ℝ) : EReal) ≤
            Filter.liminf (fun n ↦ (((uStar n) (u n - v) : ℝ) : EReal)) atTop := Iff.rfl

/-- Multivalued operator associated with a single-valued linear operator
`L : D →ₗ[ℝ] StrongDual ℝ E` defined on a submodule `D ≤ E`: singleton `{L ⟨u, hu⟩}` for `u ∈ D`
and `∅` outside `D`. -/
@[expose] def linearSubmoduleOp (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E) :
    MultivaluedOp E :=
  fun u ↦ {uStar | ∃ hu : u ∈ D, L ⟨u, hu⟩ = uStar}

/-- Definitional formula for `linearSubmoduleOp`. -/
theorem linearSubmoduleOp_def (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E) (u : E) :
    linearSubmoduleOp D L u = {uStar | ∃ hu : u ∈ D, L ⟨u, hu⟩ = uStar} := rfl

@[simp, grind =]
theorem mem_linearSubmoduleOp_iff {D : Submodule ℝ E} {L : D →ₗ[ℝ] StrongDual ℝ E}
    {u : E} {uStar : StrongDual ℝ E} :
    uStar ∈ linearSubmoduleOp D L u ↔ ∃ hu : u ∈ D, L ⟨u, hu⟩ = uStar := Iff.rfl

@[simp]
theorem linearSubmoduleOp_apply_of_mem {D : Submodule ℝ E} {L : D →ₗ[ℝ] StrongDual ℝ E}
    {u : E} (hu : u ∈ D) :
    linearSubmoduleOp D L u = {L ⟨u, hu⟩} := by
  ext uStar
  simp [hu, eq_comm]

@[simp]
theorem opDomain_linearSubmoduleOp (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E) :
    opDomain (linearSubmoduleOp D L) = (D : Set E) := by
  ext u
  simp only [mem_opDomain_iff, SetLike.mem_coe]
  exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨L ⟨u, hu⟩, hu, rfl⟩⟩

/-- Minty compatibility criterion for maximal monotonicity of a linear operator on a submodule:
if `0 ≤ L u u` on `D` and every pair `(v, vStar)` monotone-compatible with `L` belongs to the
graph of `L`, then `linearSubmoduleOp D L` is maximal monotone. -/
theorem isMaximalMonotoneOp_linearSubmoduleOp_of_minty {D : Submodule ℝ E}
    {L : D →ₗ[ℝ] StrongDual ℝ E}
    (hpos : ∀ u : D, 0 ≤ L u (u : E))
    (hminty : ∀ (v : E) (vStar : StrongDual ℝ E),
      (∀ u : D, 0 ≤ (L u - vStar) ((u : E) - v)) → ∃ u : D, (u : E) = v ∧ L u = vStar) :
    IsMaximalMonotoneOp (linearSubmoduleOp D L) := by
  rw [isMaximalMonotoneOp_iff]
  refine ⟨?_, fun v vStar hcompat ↦ ?_⟩
  · rintro x y xStar yStar ⟨hx, rfl⟩ ⟨hy, rfl⟩
    have hsub : L ⟨x, hx⟩ - L ⟨y, hy⟩ = L (⟨x, hx⟩ - ⟨y, hy⟩) := (L.map_sub _ _).symm
    rw [hsub]
    exact hpos (⟨x, hx⟩ - ⟨y, hy⟩)
  · obtain ⟨u, rfl, rfl⟩ := hminty v vStar fun u ↦ hcompat ⟨u.2, rfl⟩
    exact ⟨u.2, rfl⟩

/-- Any linear maximal monotone operator `(D, L)` has dense domain `D` in `E`. -/
theorem dense_of_isMaximalMonotoneOp_linearSubmoduleOp {D : Submodule ℝ E}
    {L : D →ₗ[ℝ] StrongDual ℝ E} (hL : IsMaximalMonotoneOp (linearSubmoduleOp D L)) :
    Dense (D : Set E) := by
  obtain ⟨hmono, hpt⟩ := isMaximalMonotoneOp_iff.mp hL
  rw [dense_iff_closure_eq]
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_compl.mpr hne
  rw [mem_compl_iff, ← Submodule.topologicalClosure_coe] at hx₀
  obtain ⟨f, α, hfx₀, hfD⟩ := geometric_hahn_banach_point_closed
    D.topologicalClosure.convex D.isClosed_topologicalClosure hx₀
  have hα : α < 0 := by
    simpa using hfD 0 D.topologicalClosure.zero_mem
  have hf_vanish : ∀ u : D, f (u : E) = 0 := by
    intro u
    by_contra hfu
    have hmem : (((α - 1) / f (u : E)) • (u : E)) ∈ D.topologicalClosure :=
      Submodule.le_topologicalClosure D (D.smul_mem ((α - 1) / f (u : E)) u.2)
    have hlt := hfD _ hmem
    rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu] at hlt
    linarith
  have h0_mem : f ∈ linearSubmoduleOp D L 0 := by
    refine hpt 0 f fun v vStar ⟨hv, hv_eq⟩ ↦ ?_
    subst hv_eq
    have hv0 : 0 ≤ (L ⟨v, hv⟩ - 0) (v - 0) :=
      hmono (u := v) (v := 0) (uStar := L ⟨v, hv⟩) (vStar := 0) ⟨hv, rfl⟩ ⟨D.zero_mem, L.map_zero⟩
    simp only [sub_zero, sub_apply, hf_vanish ⟨v, hv⟩] at hv0 ⊢
    exact hv0
  obtain ⟨_, hf0⟩ := h0_mem
  have hzero : L 0 = f := hf0
  rw [L.map_zero] at hzero
  subst hzero
  simp only [zero_apply] at hfx₀
  linarith

/-- Every linear maximal monotone operator `(D, L)` has a norm-closed graph in
`E × StrongDual ℝ E`. -/
theorem isClosed_opGraph_linearSubmoduleOp {D : Submodule ℝ E}
    {L : D →ₗ[ℝ] StrongDual ℝ E} (hL : IsMaximalMonotoneOp (linearSubmoduleOp D L)) :
    IsClosed (opGraph (linearSubmoduleOp D L)) :=
  isClosed_opGraph_of_isMaximalMonotoneOp hL

/-- Adjoint positivity for a linear maximal monotone operator `(D, L)`: if `(w, g)` lies in the
graph of the adjoint of `L` (`∀ v : D, L v w = g v`), then `0 ≤ g w`. -/
theorem nonneg_apply_of_isMaximalMonotoneOp_linearSubmoduleOp {D : Submodule ℝ E}
    {L : D →ₗ[ℝ] StrongDual ℝ E} (hL : IsMaximalMonotoneOp (linearSubmoduleOp D L))
    {w : E} {g : StrongDual ℝ E} (hadj : ∀ v : D, L v w = g (v : E)) :
    0 ≤ g w := by
  obtain ⟨hmono, hpt⟩ := isMaximalMonotoneOp_iff.mp hL
  by_contra! hlt
  have hmem : -g ∈ linearSubmoduleOp D L w := by
    refine hpt w (-g) fun v vStar ⟨hv, hv_eq⟩ ↦ ?_
    subst hv_eq
    have hv_nonneg : 0 ≤ L ⟨v, hv⟩ v := by
      simpa using hmono (u := v) (v := 0) (uStar := L ⟨v, hv⟩) (vStar := 0)
        ⟨hv, rfl⟩ ⟨D.zero_mem, L.map_zero⟩
    have hcalc : (L ⟨v, hv⟩ - -g) (v - w) =
        L ⟨v, hv⟩ v - L ⟨v, hv⟩ w + g v - g w := by
      simp only [sub_neg_eq_add, add_apply, map_sub]; ring
    rw [hcalc, hadj ⟨v, hv⟩]
    linarith
  obtain ⟨hw, hLw⟩ := hmem
  have hgw := hadj ⟨w, hw⟩
  rw [hLw, neg_apply] at hgw
  linarith

/-- Given a submodule `D ≤ E` and a linear operator `L : D →ₗ[ℝ] StrongDual ℝ E`, a multivalued
operator `A : E → Set (StrongDual ℝ E)` is `L`-pseudomonotone (pseudomonotone with respect to
`D`) if `(a)` each `A u` is nonempty, closed, and convex, `(b)` `IsFiniteDimWeakUSCOp A` holds,
and `(c')` whenever `u : ℕ → D` satisfies `u_n ⇀ u₀` weakly in `E`, `L u_n ⇀ L u₀` weakly in
`StrongDual ℝ E`, `uStar_n ∈ A u_n`, `uStar_n ⇀ uStar₀` weakly in `StrongDual ℝ E`, and
`limsup (uStar_n (u_n - u₀)) ≤ 0`, we have `uStar₀ ∈ A u₀` and `uStar_n u_n → uStar₀ u₀`. -/
@[expose] def IsLPseudomonotoneOp (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E)
    (A : MultivaluedOp E) : Prop :=
  (∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u)) ∧
  IsFiniteDimWeakUSCOp A ∧
  ∀ (u : ℕ → D) (uStar : ℕ → StrongDual ℝ E) (u₀ : D) (uStar₀ : StrongDual ℝ E),
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n : E)) atTop (𝓝 (toWeakSpace ℝ E (u₀ : E))) →
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (L (u n))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (L u₀))) →
    (∀ n, uStar n ∈ A (u n : E)) →
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) uStar₀)) →
    Filter.limsup (fun n ↦ (uStar n) ((u n : E) - (u₀ : E))) atTop ≤ 0 →
    uStar₀ ∈ A (u₀ : E) ∧ Tendsto (fun n ↦ (uStar n) (u n : E)) atTop (𝓝 (uStar₀ (u₀ : E)))

/-- Definitional characterization of `IsLPseudomonotoneOp`. -/
theorem isLPseudomonotoneOp_def (D : Submodule ℝ E) (L : D →ₗ[ℝ] StrongDual ℝ E)
    (A : MultivaluedOp E) :
    IsLPseudomonotoneOp D L A ↔
      (∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u)) ∧
      IsFiniteDimWeakUSCOp A ∧
      ∀ (u : ℕ → D) (uStar : ℕ → StrongDual ℝ E) (u₀ : D) (uStar₀ : StrongDual ℝ E),
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n : E)) atTop (𝓝 (toWeakSpace ℝ E (u₀ : E))) →
        Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (L (u n))) atTop
          (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (L u₀))) →
        (∀ n, uStar n ∈ A (u n : E)) →
        Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar n)) atTop
          (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) uStar₀)) →
        Filter.limsup (fun n ↦ (uStar n) ((u n : E) - (u₀ : E))) atTop ≤ 0 →
        uStar₀ ∈ A (u₀ : E) ∧
          Tendsto (fun n ↦ (uStar n) (u n : E)) atTop (𝓝 (uStar₀ (u₀ : E))) := Iff.rfl

end MultivaluedOperators

/-! ### Convex subdifferential and Hilbert maximal monotonicity -/

section ConvexSubdiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex subdifferential `∂_c f(u)` of an extended-real functional `f : E → EReal` at `u`,
consisting of all `uStar : StrongDual ℝ E` with `f u` finite and
`f u + uStar (v - u) ≤ f v` for every `v : E`. -/
@[expose] def convexSubdiff (f : E → EReal) (u : E) : Set (StrongDual ℝ E) :=
  {uStar | f u ≠ ⊥ ∧ f u ≠ ⊤ ∧ ∀ v : E, f u + ((uStar (v - u) : ℝ) : EReal) ≤ f v}

/-- Definitional formula for `convexSubdiff`. -/
theorem convexSubdiff_def (f : E → EReal) (u : E) :
    convexSubdiff f u =
      {uStar | f u ≠ ⊥ ∧ f u ≠ ⊤ ∧ ∀ v : E, f u + ((uStar (v - u) : ℝ) : EReal) ≤ f v} := rfl

@[simp, grind =]
theorem mem_convexSubdiff_iff {f : E → EReal} {u : E} {uStar : StrongDual ℝ E} :
    uStar ∈ convexSubdiff f u ↔
      f u ≠ ⊥ ∧ f u ≠ ⊤ ∧ ∀ v : E, f u + ((uStar (v - u) : ℝ) : EReal) ≤ f v := Iff.rfl

/-- Agreement of `convexSubdiff` with `TauCeti.subdifferential` for the dual pairing
`(topDualPairing ℝ E).flip`. -/
theorem convexSubdiff_eq_subdifferential (f : E → EReal) (u : E) :
    convexSubdiff f u = TauCeti.subdifferential (topDualPairing ℝ E).flip f u := by
  ext uStar
  simp [mem_convexSubdiff_iff, TauCeti.mem_subdifferential_iff]

/-- At every point `u : E`, `convexSubdiff f u` is norm-closed in `StrongDual ℝ E`. -/
theorem isClosed_convexSubdiff (f : E → EReal) (u : E) : IsClosed (convexSubdiff f u) := by
  rw [convexSubdiff_eq_subdifferential]
  exact TauCeti.isClosed_subdifferential _ (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).continuous)
    f u

/-- At every point `u : E`, `convexSubdiff f u` is convex in `StrongDual ℝ E`. -/
theorem convex_convexSubdiff (f : E → EReal) (u : E) : Convex ℝ (convexSubdiff f u) := by
  rw [convexSubdiff_eq_subdifferential]
  exact TauCeti.convex_subdifferential _ f u

/-- For every extended-real functional `f : E → EReal`, its convex subdifferential `convexSubdiff f`
is a monotone multivalued operator. -/
theorem isMonotoneOp_convexSubdiff (f : E → EReal) : IsMonotoneOp (convexSubdiff f) := by
  intro u v uStar vStar hu hv
  rw [convexSubdiff_eq_subdifferential] at hu hv
  have h := TauCeti.apply_le_apply_of_mem_subdifferential (topDualPairing ℝ E).flip hv hu
  change vStar (u - v) ≤ uStar (u - v) at h
  rw [sub_apply]
  linarith

/-- On a real Hilbert space `H`, the convex subdifferential `convexSubdiff f` of any proper,
lower semicontinuous functional `f : H → EReal` with convex real epigraph is maximal monotone. -/
theorem isMaximalMonotoneOp_convexSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf_proper : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f) :
    IsMaximalMonotoneOp (convexSubdiff f) := by
  rw [isMaximalMonotoneOp_iff]
  refine ⟨isMonotoneOp_convexSubdiff f, fun u uStar hcompat ↦ ?_⟩
  set w : H := (InnerProductSpace.toDual ℝ H).symm uStar
  have hw (z : H) : ⟪w, z⟫ = uStar z := InnerProductSpace.toDual_symm_apply
  obtain ⟨p, hp, -⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent hf_proper hf_conv hf_lsc one_pos (u + w)
  have hp_sub : ((1 : ℝ≥0) : ℝ)⁻¹ • (u + w - p) ∈ TauCeti.subdifferential (innerₗ H) f p :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_proper hf_conv one_pos).mp hp
  simp only [NNReal.coe_one, inv_one, one_smul] at hp_sub
  rcases TauCeti.mem_subdifferential_iff (innerₗ H) |>.mp hp_sub with ⟨hp_bot, hp_top, hp_le⟩
  let vStar : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (u + w - p)
  have hvStar_mem : vStar ∈ convexSubdiff f p := by
    refine ⟨hp_bot, hp_top, fun z ↦ ?_⟩
    have hinner : vStar (z - p) = innerₗ H (z - p) (u + w - p) := by
      rw [InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]
    rw [hinner]
    exact hp_le z
  have hmon := hcompat hvStar_mem
  have hcalc : (vStar - uStar) (p - u) = -‖p - u‖ ^ 2 := by
    change InnerProductSpace.toDual ℝ H (u + w - p) (p - u) - uStar (p - u) = -‖p - u‖ ^ 2
    rw [InnerProductSpace.toDual_apply_apply, ← hw (p - u), ← inner_sub_left,
      show u + w - p - w = -(p - u) by abel, inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hcalc] at hmon
  have hpu : p = u := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (p - u)]) (norm_nonneg _)))
  have heq : vStar = uStar := by
    ext z
    rw [show vStar z = ⟪u + w - p, z⟫ from rfl, hpu, add_sub_cancel_left, hw z]
  rw [← hpu, ← heq]
  exact hvStar_mem

end ConvexSubdiff

/-! ### Clarke generalized gradient properties, linear pullbacks, and Clarke regularity -/

section ClarkeProperties

/-- General norm-to-weak sequential closed-graph criterion for `IsFiniteDimWeakUSCOp` on a
reflexive normed space: if `M` is locally bounded and sequentially norm-to-weak closed, then
`{x : E | M x ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W}` is norm-open for every weakly open `W`, and
in particular `IsFiniteDimWeakUSCOp M` holds. -/
private lemma isOpen_preimage_toWeakSpace_of_seqClosed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {M : MultivaluedOp E}
    (hloc : ∀ x₀ : E, ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ x ∈ ball x₀ r, ∀ ξ ∈ M x, ‖ξ‖ ≤ C)
    (hclosed : ∀ (x : ℕ → E) (x₀ : E) (ξ : ℕ → StrongDual ℝ E) (ξ₀ : StrongDual ℝ E),
      Tendsto x atTop (𝓝 x₀) → (∀ n, ξ n ∈ M (x n)) →
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (ξ n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) ξ₀)) →
      ξ₀ ∈ M x₀)
    {W : Set (WeakSpace ℝ (StrongDual ℝ E))} (hW : IsOpen W) :
    IsOpen {x : E | M x ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W} := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  by_contra! hnot
  choose x hx_ball hx_not using fun n : ℕ ↦
    not_subset.mp (hnot (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  choose ξ hξM hξW using fun n : ℕ ↦ not_subset.mp (hx_not n)
  have hxlim : Tendsto x atTop (𝓝 x₀) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (mem_ball.mp (hx_ball n)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, hr, C, hC⟩ := hloc x₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxlim r hr
  have hrefl_dual : Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hE
  have hseq : IsSeqCompact
      (toWeakSpace ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) C) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual 0 C)
  obtain ⟨-, ⟨ξ₀, -, rfl⟩, φ, hφ, hξlim⟩ := hseq
    (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (ξ (k + N))) fun k ↦
      mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
        (hC _ (hN (k + N) (Nat.le_add_left N k)) _ (hξM (k + N))))
  have hx_sub : Tendsto (fun k ↦ x (φ k + N)) atTop (𝓝 x₀) :=
    hxlim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hξ₀_mem : ξ₀ ∈ M x₀ :=
    hclosed (fun k ↦ x (φ k + N)) x₀ (fun k ↦ ξ (φ k + N)) ξ₀ hx_sub
      (fun k ↦ hξM (φ k + N)) hξlim
  have hξ₀_notW : toWeakSpace ℝ (StrongDual ℝ E) ξ₀ ∈ Wᶜ :=
    hW.isClosed_compl.mem_of_tendsto hξlim (Eventually.of_forall fun k ↦ hξW (φ k + N))
  exact hξ₀_notW (hx₀ hξ₀_mem)

section SeminormedClarke

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive homogeneity of the Clarke directional derivative `clarkeDirDeriv F u` for locally
Lipschitz `F : E → ℝ` and `0 < c`. -/
theorem clarkeDirDeriv_smul_pos_of_locallyLipschitz {F : E → ℝ} (hF : LocallyLipschitz F)
    (u v : E) {c : ℝ} (hc : 0 < c) :
    TauCeti.clarkeDirDeriv F u (c • v) = c * TauCeti.clarkeDirDeriv F u v :=
  TauCeti.clarkeDirDeriv_smul_of_pos isOpen_univ hF.locallyLipschitzOn (mem_univ u) v hc

/-- Nonnegative homogeneity of `clarkeDirDeriv F u` for locally Lipschitz `F : E → ℝ` and
`0 ≤ c`. -/
theorem clarkeDirDeriv_smul_nonneg_of_locallyLipschitz {F : E → ℝ} (hF : LocallyLipschitz F)
    (u v : E) {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.clarkeDirDeriv F u (c • v) = c * TauCeti.clarkeDirDeriv F u v :=
  TauCeti.clarkeDirDeriv_smul_nonneg isOpen_univ hF.locallyLipschitzOn (mem_univ u) v hc

/-- Directional subadditivity of `clarkeDirDeriv F u` for locally Lipschitz `F : E → ℝ`. -/
theorem clarkeDirDeriv_add_le_of_locallyLipschitz {F : E → ℝ} (hF : LocallyLipschitz F)
    (u v w : E) :
    TauCeti.clarkeDirDeriv F u (v + w) ≤
      TauCeti.clarkeDirDeriv F u v + TauCeti.clarkeDirDeriv F u w :=
  TauCeti.clarkeDirDeriv_add_le isOpen_univ hF.locallyLipschitzOn (mem_univ u) v w

/-- Local positive Lipschitz rank bound for `clarkeDirDeriv F u` and `clarkeSubdiff F u` when
`F : E → ℝ` is locally Lipschitz: there exists `L_u > 0` bounding both
`|clarkeDirDeriv F u v| ≤ L_u * ‖v‖` and `‖ξ‖ ≤ L_u` for all `ξ ∈ clarkeSubdiff F u`. -/
theorem exists_pos_lipschitz_bound_clarkeDirDeriv {F : E → ℝ} (hF : LocallyLipschitz F) (u : E) :
    ∃ L_u > (0 : ℝ),
      (∀ v : E, |TauCeti.clarkeDirDeriv F u v| ≤ L_u * ‖v‖) ∧
      ∀ ξ ∈ TauCeti.clarkeSubdiff F u, ‖ξ‖ ≤ L_u := by
  obtain ⟨K, r, hr, -, hlip⟩ :=
    TauCeti.exists_lipschitzOnWith_ball_of_locallyLipschitzOn isOpen_univ
      hF.locallyLipschitzOn (mem_univ u)
  refine ⟨(K : ℝ) + 1, by positivity, fun v ↦ ?_, fun ξ hξ ↦ ?_⟩
  · exact (TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith (ball_mem_nhds u hr) hlip v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  · exact (TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith
      (ball_mem_nhds u hr) hlip hξ).trans (by linarith)

/-- Joint upper semicontinuity of `(u, v) ↦ clarkeDirDeriv F u v` on `E × E` for locally Lipschitz
`F : E → ℝ`. -/
theorem upperSemicontinuous_clarkeDirDeriv {F : E → ℝ} (hF : LocallyLipschitz F) :
    UpperSemicontinuous (fun p : E × E ↦ TauCeti.clarkeDirDeriv F p.1 p.2) :=
  fun p ↦ TauCeti.upperSemicontinuousAt_clarkeDirDeriv isOpen_univ
    hF.locallyLipschitzOn (mem_univ p.1) p.2

/-- Weak-$^*$ compactness of `TauCeti.clarkeSubdiff F u` in `WeakDual ℝ E` for locally Lipschitz
`F : E → ℝ`. -/
theorem isCompact_toWeakDual_clarkeSubdiff {F : E → ℝ} (hF : LocallyLipschitz F) (u : E) :
    IsCompact (StrongDual.toWeakDual '' TauCeti.clarkeSubdiff F u) := by
  obtain ⟨L_u, hLu_pos, -, hbd⟩ := exists_pos_lipschitz_bound_clarkeDirDeriv hF u
  have hpolar : IsCompact (WeakDual.polar ℝ (ball (0 : E) L_u⁻¹)) :=
    WeakDual.isCompact_polar ℝ (ball_mem_nhds 0 (inv_pos.mpr hLu_pos))
  have hsub : StrongDual.toWeakDual '' TauCeti.clarkeSubdiff F u ⊆
      WeakDual.polar ℝ (ball (0 : E) L_u⁻¹) := by
    rintro _ ⟨ξ, hξ, rfl⟩ x hx
    rw [mem_ball_zero_iff] at hx
    calc ‖(StrongDual.toWeakDual ξ) x‖ = ‖ξ x‖ := rfl
      _ ≤ ‖ξ‖ * ‖x‖ := ξ.le_opNorm x
      _ ≤ L_u * L_u⁻¹ := mul_le_mul (hbd ξ hξ) hx.le (norm_nonneg x) hLu_pos.le
      _ = 1 := mul_inv_cancel₀ hLu_pos.ne'
  have hclosed : IsClosed (StrongDual.toWeakDual '' TauCeti.clarkeSubdiff F u) := by
    have heq : StrongDual.toWeakDual '' TauCeti.clarkeSubdiff F u =
        ⋂ v : E, {w : WeakDual ℝ E | w v ≤ TauCeti.clarkeDirDeriv F u v} := by
      ext w
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact mem_iInter.mpr fun v ↦ hξ v
      · intro hw
        refine ⟨WeakDual.toStrongDual w, fun v ↦ mem_iInter.mp hw v, ?_⟩
        exact WeakDual.toWeakDual_toStrongDual w
    rw [heq]
    exact isClosed_iInter fun v ↦ isClosed_le (WeakDual.eval_continuous v) continuous_const
  exact hpolar.of_isClosed_subset hclosed hsub

/-- Sequential norm-to-weak-$^*$ graph closedness of `TauCeti.clarkeSubdiff F`: if `F` is locally
Lipschitz, `u_n → u₀` in norm in `E`, `ξ_n ∈ clarkeSubdiff F (u_n)`, and `ξ_n → ξ₀` in
`WeakDual ℝ E`, then `ξ₀ ∈ clarkeSubdiff F u₀`. -/
theorem mem_clarkeSubdiff_of_tendsto_weakDual {F : E → ℝ} (hF : LocallyLipschitz F)
    {u : ℕ → E} {u₀ : E} {ξ : ℕ → StrongDual ℝ E} {ξ₀ : StrongDual ℝ E}
    (hu : Tendsto u atTop (𝓝 u₀)) (hξ : ∀ n, ξ n ∈ TauCeti.clarkeSubdiff F (u n))
    (hlim : Tendsto (fun n ↦ StrongDual.toWeakDual (ξ n)) atTop (𝓝 (StrongDual.toWeakDual ξ₀))) :
    ξ₀ ∈ TauCeti.clarkeSubdiff F u₀ := by
  intro v
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr : TauCeti.clarkeDirDeriv F u₀ v < TauCeti.clarkeDirDeriv F u₀ v + ε := by linarith
  have hpair : Tendsto (fun n ↦ (u n, v)) atTop (𝓝 (u₀, v)) :=
    hu.prodMk_nhds tendsto_const_nhds
  have hev := hpair.eventually
    (TauCeti.eventually_clarkeDirDeriv_lt isOpen_univ hF.locallyLipschitzOn (mem_univ u₀) hr)
  have heval : Tendsto (fun n ↦ (ξ n) v) atTop (𝓝 (ξ₀ v)) :=
    ((WeakDual.eval_continuous v).tendsto (StrongDual.toWeakDual ξ₀)).comp hlim
  exact le_of_tendsto heval (hev.mono fun n hn ↦ (hξ n v).trans hn.le)

/-- Support-function greatest-value identity for locally Lipschitz `F : E → ℝ`:
`clarkeDirDeriv F u v = max {ξ v | ξ ∈ clarkeSubdiff F u}`. -/
theorem isGreatest_eval_clarkeSubdiff_of_locallyLipschitz {F : E → ℝ} (hF : LocallyLipschitz F)
    (u v : E) :
    IsGreatest ((fun ξ : StrongDual ℝ E ↦ ξ v) '' TauCeti.clarkeSubdiff F u)
      (TauCeti.clarkeDirDeriv F u v) :=
  TauCeti.isGreatest_eval_clarkeSubdiff isOpen_univ hF.locallyLipschitzOn (mem_univ u) v

/-- Precomposing a locally Lipschitz functional `J : G → ℝ` with a continuous linear map
`ι : E →L[ℝ] G` preserves `LocallyLipschitz`. -/
theorem locallyLipschitz_comp_continuousLinearMap {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {J : G → ℝ} (hJ : LocallyLipschitz J) (ι : E →L[ℝ] G) :
    LocallyLipschitz (J ∘ ι) := by
  intro u
  obtain ⟨K, U, hU, hlip⟩ := hJ (ι u)
  exact ⟨K * ‖ι‖₊, ι ⁻¹' U, ι.continuous.continuousAt.preimage_mem_nhds hU,
    hlip.comp ι.lipschitzWith.lipschitzOnWith (Subset.refl _)⟩

/-- Directional chain inequality along a continuous linear map `ι : E →L[ℝ] G`: for locally
Lipschitz `J : G → ℝ`, `clarkeDirDeriv (J ∘ ι) u v ≤ clarkeDirDeriv J (ι u) (ι v)`. -/
theorem clarkeDirDeriv_comp_continuousLinearMap_le {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {J : G → ℝ} (hJ : LocallyLipschitz J) (ι : E →L[ℝ] G) (u v : E) :
    TauCeti.clarkeDirDeriv (J ∘ ι) u v ≤ TauCeti.clarkeDirDeriv J (ι u) (ι v) := by
  have hJι : LocallyLipschitz (J ∘ ι) := locallyLipschitz_comp_continuousLinearMap hJ ι
  have htend : Tendsto (fun p : E × ℝ ↦ (ι p.1, p.2))
      (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (ι u) ×ˢ 𝓝[>] (0 : ℝ)) :=
    ((ι.continuous.tendsto u).comp tendsto_fst).prodMk tendsto_snd
  have heq : (fun p : E × ℝ ↦ ((J ∘ ι) (p.1 + p.2 • v) - (J ∘ ι) p.1) / p.2) =
      (fun q : G × ℝ ↦ (J (q.1 + q.2 • ι v) - J q.1) / q.2) ∘
        (fun p : E × ℝ ↦ (ι p.1, p.2)) := by
    ext p
    simp [Function.comp_apply, map_add, map_smul]
  have hcob : ((𝓝 u ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : E × ℝ ↦ (ι p.1, p.2))).IsCoboundedUnder (· ≤ ·)
      (fun q : G × ℝ ↦ (J (q.1 + q.2 • ι v) - J q.1) / q.2) := by
    have hc := TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ
      hJι.locallyLipschitzOn (mem_univ u) v
    rwa [heq] at hc
  rw [TauCeti.clarkeDirDeriv_def, TauCeti.clarkeDirDeriv_def, heq]
  change Filter.limsup (fun q : G × ℝ ↦ (J (q.1 + q.2 • ι v) - J q.1) / q.2)
      ((𝓝 u ×ˢ 𝓝[>] (0 : ℝ)).map (fun p : E × ℝ ↦ (ι p.1, p.2))) ≤ _
  exact Filter.limsup_le_limsup_of_le htend hcob
    (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ
      hJ.locallyLipschitzOn (mem_univ (ι u)) (ι v))

/-- Generalized gradient chain inclusion along an injective continuous linear map
`ι : E →L[ℝ] G`: for locally Lipschitz `J : G → ℝ` and `η ∈ clarkeSubdiff (J ∘ ι) u`, there
exists `ξ ∈ clarkeSubdiff J (ι u)` such that `η = ξ.comp ι`. -/
theorem clarkeSubdiff_comp_continuousLinearMap_subset {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {J : G → ℝ} (hJ : LocallyLipschitz J) {ι : E →L[ℝ] G}
    (hι : Injective ι) (u : E) :
    ∀ η ∈ TauCeti.clarkeSubdiff (J ∘ ι) u,
      ∃ ξ ∈ TauCeti.clarkeSubdiff J (ι u), η = ξ.comp ι := by
  intro η hη
  let e : E ≃ₗ[ℝ] LinearMap.range ι.toLinearMap := LinearEquiv.ofInjective ι.toLinearMap hι
  let f₀ : G →ₗ.[ℝ] ℝ := ⟨LinearMap.range ι.toLinearMap, η.toLinearMap.comp e.symm.toLinearMap⟩
  have hf₀ : ∀ w : f₀.domain, f₀ w ≤ TauCeti.clarkeDirDeriv J (ι u) (w : G) := by
    intro w
    have hw_eq : (w : G) = ι (e.symm w) := by
      have h1 := congrArg Subtype.val (e.apply_symm_apply w)
      exact h1.symm
    rw [hw_eq]
    exact (hη (e.symm w)).trans (clarkeDirDeriv_comp_continuousLinearMap_le hJ ι u (e.symm w))
  obtain ⟨K, r, hr, -, hlip⟩ :=
    TauCeti.exists_lipschitzOnWith_ball_of_locallyLipschitzOn isOpen_univ
      hJ.locallyLipschitzOn (mem_univ (ι u))
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀
    (TauCeti.clarkeDirDeriv J (ι u))
    (fun c hc w ↦ clarkeDirDeriv_smul_pos_of_locallyLipschitz hJ (ι u) w hc)
    (clarkeDirDeriv_add_le_of_locallyLipschitz hJ (ι u)) hf₀
  have hg_bd : ∀ y : G, ‖g y‖ ≤ (K : ℝ) * ‖y‖ := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hpos := (hg_le y).trans ((le_abs_self _).trans
      (TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith (ball_mem_nhds (ι u) hr) hlip y))
    have hneg := (hg_le (-y)).trans ((le_abs_self _).trans
      (TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith (ball_mem_nhds (ι u) hr) hlip (-y)))
    rw [g.map_neg, norm_neg] at hneg
    exact ⟨by linarith, hpos⟩
  refine ⟨g.mkContinuous K hg_bd, fun y ↦ hg_le y, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv := hg_ext (e v)
  have hev : ((e v : LinearMap.range ι.toLinearMap) : G) = ι v := rfl
  have hf₀v : f₀ (e v) = η v := by
    change η (e.symm (e v)) = η v
    rw [e.symm_apply_apply]
  simpa [hev, hf₀v] using hv.symm

end SeminormedClarke

section NormedClarkeUSC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a reflexive normed space, the Clarke generalized gradient `TauCeti.clarkeSubdiff F` of
a locally Lipschitz functional `F : E → ℝ` satisfies `IsFiniteDimWeakUSCOp`. -/
theorem isFiniteDimWeakUSCOp_clarkeSubdiff
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {F : E → ℝ}
    (hF : LocallyLipschitz F) :
    IsFiniteDimWeakUSCOp (TauCeti.clarkeSubdiff F) := by
  intro V _ W hW
  have hopen : IsOpen {x : E | TauCeti.clarkeSubdiff F x ⊆
      toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W} := by
    refine isOpen_preimage_toWeakSpace_of_seqClosed hE (fun x₀ ↦ ?_)
      (fun x x₀ ξ ξ₀ hx hξ hξlim ↦ ?_) hW
    · obtain ⟨K, r, hr, -, hlip⟩ :=
        TauCeti.exists_lipschitzOnWith_ball_of_locallyLipschitzOn isOpen_univ
          hF.locallyLipschitzOn (mem_univ x₀)
      exact ⟨r, hr, K, fun y hy η hη ↦
        TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (isOpen_ball.mem_nhds hy) hlip hη⟩
    · refine mem_clarkeSubdiff_of_tendsto_weakDual hF hx hξ ?_
      exact ((weakSpaceStrongDualEquivWeakDual hE).continuous.tendsto _).comp hξlim
  exact hopen.preimage continuous_subtype_val

/-- On a reflexive normed space, for any locally Lipschitz `F : E → ℝ`, any continuous linear
operator `S : E →L[ℝ] StrongDual ℝ E`, and any shift `u₀ : E`, the perturbed multivalued operator
`u ↦ {S u + ξ | ξ ∈ clarkeSubdiff F (u + u₀)}` satisfies `IsFiniteDimWeakUSCOp`. -/
theorem isFiniteDimWeakUSCOp_add_clarkeSubdiff_translate
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {F : E → ℝ}
    (hF : LocallyLipschitz F) (S : E →L[ℝ] StrongDual ℝ E) (u₀ : E) :
    IsFiniteDimWeakUSCOp (fun u ↦ {S u + ξ | ξ ∈ TauCeti.clarkeSubdiff F (u + u₀)}) := by
  intro V _ W hW
  have hopen : IsOpen {x : E | {S x + ξ | ξ ∈ TauCeti.clarkeSubdiff F (x + u₀)} ⊆
      toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' W} := by
    refine isOpen_preimage_toWeakSpace_of_seqClosed hE (fun x₀ ↦ ?_)
      (fun x x₀ η η₀ hx hη hηlim ↦ ?_) hW
    · obtain ⟨K, r, hr, -, hlip⟩ :=
        TauCeti.exists_lipschitzOnWith_ball_of_locallyLipschitzOn isOpen_univ
          hF.locallyLipschitzOn (mem_univ (x₀ + u₀))
      refine ⟨r, hr, ‖S‖ * (‖x₀‖ + r) + K, fun y hy ζ ⟨ξ, hξ, hζ⟩ ↦ ?_⟩
      subst hζ
      have hy_shift : y + u₀ ∈ ball (x₀ + u₀) r := by
        simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
      have hξ_norm : ‖ξ‖ ≤ K :=
        TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith
          (isOpen_ball.mem_nhds hy_shift) hlip hξ
      have hy_norm : ‖y‖ ≤ ‖x₀‖ + r := by
        have hdist : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
        linarith [norm_sub_norm_le y x₀]
      have hSy : ‖S‖ * ‖y‖ ≤ ‖S‖ * (‖x₀‖ + r) :=
        mul_le_mul_of_nonneg_left hy_norm (norm_nonneg S)
      linarith [norm_add_le (S y) ξ, S.le_opNorm y]
    · choose ξ hξ hη_eq using hη
      have hSx : Tendsto (fun n ↦ S (x n)) atTop (𝓝 (S x₀)) :=
        (S.continuous.tendsto x₀).comp hx
      have hSx_weak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (S (x n))) atTop
          (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (S x₀))) :=
        ((toWeakSpaceCLM ℝ (StrongDual ℝ E)).continuous.tendsto (S x₀)).comp hSx
      have hξ_weak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (ξ n)) atTop
          (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (η₀ - S x₀))) := by
        have hsub : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (η n - S (x n))) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (η₀ - S x₀))) := by
          change Tendsto (fun n ↦ toWeakSpaceCLM ℝ (StrongDual ℝ E) (η n - S (x n))) atTop
            (𝓝 (toWeakSpaceCLM ℝ (StrongDual ℝ E) (η₀ - S x₀)))
          simp only [map_sub]
          exact hηlim.sub hSx_weak
        exact hsub.congr fun n ↦ congrArg (toWeakSpace ℝ (StrongDual ℝ E))
          (eq_sub_of_add_eq' (hη_eq n)).symm
      have hξ₀_mem : η₀ - S x₀ ∈ TauCeti.clarkeSubdiff F (x₀ + u₀) :=
        mem_clarkeSubdiff_of_tendsto_weakDual hF (hx.add_const u₀) hξ
          (((weakSpaceStrongDualEquivWeakDual hE).continuous.tendsto _).comp hξ_weak)
      exact ⟨η₀ - S x₀, hξ₀_mem, add_sub_cancel (S x₀) η₀⟩
  exact hopen.preimage continuous_subtype_val

end NormedClarkeUSC

section ClarkeRegularity

/-- A functional `F : E → ℝ` is Clarke regular at `x : E` if for every direction `v : E`, the
one-sided directional derivative of `h ↦ F (x + h • v)` at `0` from the right exists and equals
`TauCeti.clarkeDirDeriv F x v`. -/
@[expose] def IsClarkeRegularAt {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (x : E) : Prop :=
  ∀ v : E, HasDerivWithinAt (fun h : ℝ ↦ F (x + h • v))
    (TauCeti.clarkeDirDeriv F x v) (Ioi 0) 0

/-- Definitional characterization of `IsClarkeRegularAt`. -/
theorem isClarkeRegularAt_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (x : E) :
    IsClarkeRegularAt F x ↔
      ∀ v : E, HasDerivWithinAt (fun h : ℝ ↦ F (x + h • v))
        (TauCeti.clarkeDirDeriv F x v) (Ioi 0) 0 := Iff.rfl

/-- A functional `F : E → ℝ` is Clarke regular if it is Clarke regular at every point `x : E`. -/
@[expose] def IsClarkeRegular {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) : Prop :=
  ∀ x : E, IsClarkeRegularAt F x

/-- Definitional characterization of `IsClarkeRegular`. -/
theorem isClarkeRegular_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) :
    IsClarkeRegular F ↔ ∀ x : E, IsClarkeRegularAt F x := Iff.rfl

/-- Every convex locally Lipschitz functional `F : E → ℝ` on a real seminormed space is Clarke
regular at every point. -/
theorem isClarkeRegular_of_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF_lip : LocallyLipschitz F) (hF_conv : ConvexOn ℝ univ F) :
    IsClarkeRegular F := by
  intro x v
  let φ : ℝ → ℝ := fun h ↦ F (x + h • v)
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
    have haff : x + (s * a + t * b) • v = s • (x + a • v) + t • (x + b • v) := by
      calc x + (s * a + t * b) • v
          = (s + t) • x + ((s * a) • v + (t * b) • v) := by rw [hst, one_smul, add_smul]
        _ = (s • x + t • x) + (s • (a • v) + t • (b • v)) := by rw [add_smul, mul_smul, mul_smul]
        _ = s • (x + a • v) + t • (x + b • v) := by rw [smul_add, smul_add]; abel
    simpa only [φ, smul_eq_mul, haff] using hF_conv.2 (mem_univ _) (mem_univ _) hs ht hst
  have hd : HasDerivWithinAt φ (derivWithin φ (Ioi 0) 0) (Ioi 0) 0 :=
    hφ_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  set d := derivWithin φ (Ioi 0) 0
  have hslope : Tendsto (fun h : ℝ ↦ (F (x + h • v) - F x) / h) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
    refine hs.congr fun h ↦ ?_
    simp [φ, slope_def_field]
  have hd_le : d ≤ TauCeti.clarkeDirDeriv F x v := by
    have hcob : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
        (fun h : ℝ ↦ (F (x + h • v) - F x) / h) :=
      hslope.isBoundedUnder_ge.isCoboundedUnder_le
    rw [← hslope.limsup_eq, TauCeti.clarkeDirDeriv_def]
    exact Filter.limsup_le_limsup_of_le ((tendsto_const_nhds (x := x)).prodMk tendsto_id) hcob
      (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hF_lip.locallyLipschitzOn
        (mem_univ x) v)
  have hclarke_le : TauCeti.clarkeDirDeriv F x v ≤ d := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_s : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (F (x + s • v) - F x) / s < d + ε / 2 :=
      hslope.eventually (gt_mem_nhds (by linarith))
    obtain ⟨s, hs_lt, hs_pos⟩ :=
      (hev_s.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    change (0 : ℝ) < s at hs_pos
    have hcont_w : Continuous (fun w : E ↦ (F (w + s • v) - F w) / s) :=
      ((hF_lip.continuous.comp (continuous_id.add continuous_const)).sub
        hF_lip.continuous).div_const s
    have hU : {w : E | (F (w + s • v) - F w) / s < d + ε / 2} ∈ 𝓝 x :=
      (isOpen_lt hcont_w continuous_const).mem_nhds hs_lt
    have hquot : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (F (p.1 + p.2 • v) - F p.1) / p.2 ≤ d + ε := by
      filter_upwards [prod_mem_prod hU (Ioo_mem_nhdsGT hs_pos)] with p ⟨hpw, hpt₀, hpt₁⟩
      have hconv_step : F (p.1 + p.2 • v) ≤
          (1 - p.2 / s) * F p.1 + (p.2 / s) * F (p.1 + s • v) := by
        have hpt_eq : p.1 + p.2 • v = (1 - p.2 / s) • p.1 + (p.2 / s) • (p.1 + s • v) := by
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hs_pos.ne', ← add_assoc, ← add_smul]
          ring_nf; simp
        rw [hpt_eq]
        exact hF_conv.2 (mem_univ _) (mem_univ _)
          (sub_nonneg.mpr ((div_le_one hs_pos).mpr hpt₁.le))
          (div_nonneg hpt₀.le hs_pos.le) (by ring)
      have hdiv : (F (p.1 + p.2 • v) - F p.1) / p.2 ≤ (F (p.1 + s • v) - F p.1) / s := by
        rw [div_le_iff₀ hpt₀]
        have hrew : (1 - p.2 / s) * F p.1 + (p.2 / s) * F (p.1 + s • v) - F p.1 =
            (F (p.1 + s • v) - F p.1) / s * p.2 := by ring
        linarith
      linarith [show (F (p.1 + s • v) - F p.1) / s < d + ε / 2 from hpw]
    exact Filter.limsup_le_of_le
      (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hF_lip.locallyLipschitzOn
        (mem_univ x) v) hquot
  rwa [le_antisymm hclarke_le hd_le]

/-- For a convex locally Lipschitz functional `F : E → ℝ`, the Clarke generalized gradient
`TauCeti.clarkeSubdiff F x` coincides with the convex subdifferential
`convexSubdiff (fun y ↦ (F y : EReal)) x`. -/
theorem clarkeSubdiff_eq_convexSubdiff_of_convex {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} (hF_lip : LocallyLipschitz F) (hF_conv : ConvexOn ℝ univ F)
    (x : E) :
    TauCeti.clarkeSubdiff F x = convexSubdiff (fun y ↦ (F y : EReal)) x := by
  ext ξ
  rw [TauCeti.mem_clarkeSubdiff_iff, mem_convexSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hreg := isClarkeRegular_of_convex hF_lip hF_conv x
  constructor
  · intro hξ y
    have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hreg (y - x))
    have hmono : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        (F (x + h • (y - x)) - F x) / h ≤ F y - F x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h ⟨hh₀, hh₁⟩
      have hconv_step : F (x + h • (y - x)) ≤ (1 - h) * F x + h * F y := by
        have hpt : x + h • (y - x) = (1 - h) • x + h • y := by module
        rw [hpt]
        exact hF_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hh₁.le) hh₀.le (by ring)
      rw [div_le_iff₀ hh₀]
      linarith
    have hd' : Tendsto (fun h : ℝ ↦ (F (x + h • (y - x)) - F x) / h) (𝓝[>] (0 : ℝ))
        (𝓝 (TauCeti.clarkeDirDeriv F x (y - x))) :=
      hd.congr fun h ↦ by simp [slope_def_field]
    have hle : TauCeti.clarkeDirDeriv F x (y - x) ≤ F y - F x := le_of_tendsto hd' hmono
    linarith [hξ (y - x)]
  · intro hξ v
    have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hreg v)
    have hd' : Tendsto (fun h : ℝ ↦ (F (x + h • v) - F x) / h) (𝓝[>] (0 : ℝ))
        (𝓝 (TauCeti.clarkeDirDeriv F x v)) :=
      hd.congr fun h ↦ by simp [slope_def_field]
    refine ge_of_tendsto hd' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h (hh : 0 < h)
    have hsub := hξ (x + h • v)
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul] at hsub
    rw [le_div_iff₀ hh]
    linarith

end ClarkeRegularity

end ClarkeProperties


end Papers.arxiv_2106_05136
