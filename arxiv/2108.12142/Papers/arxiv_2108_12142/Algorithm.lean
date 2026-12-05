module

public import Papers.arxiv_2108_12142.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 4 (Part 1): Distributed Algorithm, Coordinate Equivalence, and Equilibria

Formalizes the distributed algorithm formulation, conservation laws, coordinate equivalence, and
equilibrium characterization in Section 4 of `arXiv:2108.12142` (`eps_NE.tex`), inside
`namespace Papers.arxiv_2108_12142` under standard Lean axioms:

1. **Quadratic programming equivalence**: playerwise characterization of
   `GameTheory.hilbertProjection` on `GameTheory.piLpStrategySet K` and halfspace polyhedra.
2. **Algorithm 1 and $(\boldsymbol{x}, \boldsymbol{\sigma})$
   reformulation**: out-Laplacian
   and consensus-derivative conservation identities, forward invariance of
   `GameTheory.piLpStrategySet K`, consensus-mean conservation, and ODE equivalence between
   `(x, ζ)`, `(x, ϕ, ζ)`, and `(x, σ)`.
3. **Equilibrium characterization**: zeroes of `aggSystemRHS` and
   `aggAlgorithmRHS` on `aggInvariantSet K` (covering both `N = 1` and `2 ≤ N`), together with
   counterexamples on `Fin 2` showing spurious equilibria of `aggAlgorithmRHS` when the consensus
   mean invariant is omitted and non-existence of strict Lyapunov functions on unconstrained
   `Ω × ℝ^{MN}` off the zero-sum consensus-error subspace.

## Main declarations

- `eq_hilbertProjection_iff_isMinOn_qp`, `eq_hilbertProjection_polyhedron_iff_isMinOn_qp`.
- `aggOutLaplacianAction_eq_sum_sub`, `aggOutLaplacianAction_aggConsensusVec`,
  `sum_aggOutLaplacianAction_eq_zero_of_isWeightBalanced`, `sum_aggConsensusFDerivDiff_eq_zero`,
  `aggOutLaplacianAction_eq_zero_iff_exists_aggConsensusVec`,
  `symOutLaplacianGap_mul_norm_sq_le_inner_aggOutLaplacianAction`,
  `eq_zero_of_aggOutLaplacianAction_eq_zero_of_sum_eq_zero`, `aggInvariantSet`,
  `mem_piLpStrategySet_of_hasDerivWithinAt_aggStepX`,
  `sum_sub_aggLocalMap_const_of_aggAlgorithmRHS`, `consensusMean_of_aggAlgorithmRHS`,
  `hasDerivWithinAt_aggAlgorithmRHS_iff_aggSystemRHS`,
  `hasDerivWithinAt_aggAlgorithmRHS_iff_phi`, `aggSystemRHS_invariant_of_hasDerivWithinAt`.
- `aggSystemRHS_eq_zero_iff`, `aggAlgorithmRHS_eq_zero_iff_of_consensusMean`,
  `spurious_aggAlgorithmRHS_eq_zero_without_invariant`,
  `exists_nonzero_equilibrium_off_aggInvariantSet`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`, Section 4):
- `\label{q1}`: `eq_hilbertProjection_iff_isMinOn_qp`,
  `eq_hilbertProjection_polyhedron_iff_isMinOn_qp`.
- `\label{a1}`, `\label{e60}`:
  `aggOutLaplacianAction_eq_sum_sub`, `mem_piLpStrategySet_of_hasDerivWithinAt_aggStepX`,
  `sum_sub_aggLocalMap_const_of_aggAlgorithmRHS`, `consensusMean_of_aggAlgorithmRHS`,
  `hasDerivWithinAt_aggAlgorithmRHS_iff_aggSystemRHS`,
  `hasDerivWithinAt_aggAlgorithmRHS_iff_phi`, `aggSystemRHS_invariant_of_hasDerivWithinAt`.
- `\label{l10}`, `\label{e27}`: `aggSystemRHS_eq_zero_iff`,
  `aggAlgorithmRHS_eq_zero_iff_of_consensusMean`,
  `spurious_aggAlgorithmRHS_eq_zero_without_invariant`,
  `exists_nonzero_equilibrium_off_aggInvariantSet`.

## Formalization Notes

- Statement discrepancy in Lemma `\label{l10}` (`arXiv:2108.12142`, Section 4): the autonomous
  ODE right-hand side of `(\ref{e10})` admits spurious consensus equilibria when the conserved
  mean relation `(N : ℝ)⁻¹ • ∑ i, ζ i = aggTerm q x` (established from `ζ(0) = q(x(0))` and
  weight balance of `A` in `consensusMean_of_aggAlgorithmRHS`) is omitted from the equilibrium
  characterization, as witnessed under Standing Assumption 1 on `Fin 2` by
  `spurious_aggAlgorithmRHS_eq_zero_without_invariant`. Similarly, in $(\boldsymbol{x},
  \boldsymbol{\sigma})$ coordinates, `aggSystemRHS` admits
  non-equilibrium stationary points off the zero-sum consensus-error manifold `aggInvariantSet`
  (`exists_nonzero_equilibrium_off_aggInvariantSet`), so strict Lyapunov decay holds specifically
  on `aggInvariantSet`.
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

/-! ### 0. File-Local Private Helpers -/

section PrivateHelpers

private lemma nsmul_inv_smul_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 0 < N) (v : E) : N • ((N : ℝ)⁻¹ • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
    one_smul]

private lemma continuousOn_sum_fin {ι E X : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Finset ι} {t : Set X} {g : ι → X → E}
    (hg : ∀ i ∈ s, ContinuousOn (g i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma hasDerivWithinAt_withLp_prod_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {x : ℝ → E₁} {w : ℝ → E₂} {dx : E₁} {dw : E₂} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, w u)) (WithLp.toLp 2 (dx, dw)) s t ↔
      HasDerivWithinAt x dx s t ∧ HasDerivWithinAt w dw s t := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hw⟩ ↦ ?_⟩
  · convert (WithLp.fstL 2 ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t h <;> rfl
  · convert (WithLp.sndL 2 ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t h <;> rfl
  · have hp : HasDerivWithinAt (fun u ↦ (x u, w u)) (dx, dw) s t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hx hw ⊢
      convert hx.prodMk hw; ext <;> simp
    convert e.hasFDerivAt.comp_hasDerivWithinAt t hp <;> rfl

private lemma hasDerivWithinAt_piLp_iff {N : ℕ} {F : Fin N → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {x : ℝ → PiLp 2 F} {dx : PiLp 2 F} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x dx s t ↔ ∀ i, HasDerivWithinAt (fun u ↦ x u i) (dx i) s t := by
  refine ⟨fun h i ↦ (PiLp.proj 2 F i).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hp : HasDerivWithinAt (fun u i ↦ x u i) (fun i ↦ dx i) s t := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_pi']
    intro i; convert hasDerivWithinAt_iff_hasFDerivWithinAt.mp (h i); ext; simp
  convert (PiLp.continuousLinearEquiv 2 ℝ F).symm.hasFDerivAt.comp_hasDerivWithinAt t hp <;> rfl

private lemma mem_convex_of_hasDerivWithinAt_sub_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} (hne : D.Nonempty) (hcomp : IsComplete D)
    (hconv : Convex ℝ D) {x : ℝ → E} {t₀ : ℝ} (hx_cont : ContinuousOn x (Ici t₀))
    (hxd : ∀ t ≥ t₀, ∃ p ∈ D, HasDerivWithinAt x (p - x t) (Ici t) t)
    (hx₀ : x t₀ ∈ D) : ∀ t ≥ t₀, x t ∈ D := by
  classical
  intro t ht
  let proj := GameTheory.hilbertProjection D hne hcomp hconv (x t)
  let u : E := x t - proj
  let α : ℝ := ⟪u, proj⟫
  have hsep : ∀ y ∈ D, ⟪u, y⟫ ≤ α := fun y hy ↦ by
    have := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x t) hy
    rw [inner_sub_right] at this; linarith
  let p : ℝ → E := fun s ↦ if hs : s ≥ t₀ then (hxd s hs).choose else x t₀
  let g : ℝ → ℝ := fun s ↦ ⟪u, x s⟫ - α
  have hg_cont : ContinuousOn g (Ici t₀) :=
    ((innerSL ℝ u).continuous.comp_continuousOn hx_cont).sub continuousOn_const
  have hg_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt g ⟪u, p s - x s⟫ (Ici s) s := fun s hs ↦ by
    have hspec : p s ∈ D ∧ HasDerivWithinAt x (p s - x s) (Ici s) s := by
      dsimp only [p]; split_ifs with hs'
      · exact (hxd s hs').choose_spec
      · exact absurd hs hs'
    exact ((innerSL ℝ u).hasFDerivAt.comp_hasDerivWithinAt s hspec.2).sub_const α
  have hg_le : ∀ s ∈ Ici t₀, ⟪u, p s - x s⟫ ≤ -(1 : ℝ) * g s := fun s hs ↦ by
    have hp_mem : p s ∈ D := by
      dsimp only [p]; split_ifs with hs'
      · exact (hxd s hs').choose_spec.1
      · exact hx₀
    rw [inner_sub_right]; dsimp only [g]; linarith [hsep (p s) hp_mem]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont hg_deriv hg_le ht
  have hgt_nonpos : g t ≤ 0 :=
    hle.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsep (x t₀) hx₀))
      (Real.exp_pos _).le)
  have hgt_eq : g t = ‖u‖ ^ 2 := by
    dsimp only [g, α, u]; rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have hu0 : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u, sq_nonneg ‖u‖])
  rw [sub_eq_zero.mp hu0]; exact GameTheory.hilbertProjection_mem D hne hcomp hconv (x t)

private lemma hasDerivWithinAt_const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : ℝ → E} {t₀ : ℝ} (hcont : ContinuousOn ψ (Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt ψ 0 (Ici t) t) : ∀ t ≥ t₀, ψ t = ψ t₀ := by
  let g : ℝ → ℝ := fun t ↦ ‖ψ t - ψ t₀‖ ^ 2
  have hg_cont : ContinuousOn g (Ici t₀) := fun t ht ↦
    ((hcont t ht).sub continuousWithinAt_const).norm.pow 2
  have hg_deriv : ∀ t ≥ t₀, HasDerivWithinAt g (-(0 : ℝ) * g t) (Ici t) t := fun t ht ↦ by
    simpa using ODE.hasDerivWithinAt_norm_sq ((hderiv t ht).sub_const (ψ t₀))
  intro t ht
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont hg_deriv (fun _ _ ↦ le_rfl) ht
  have hg0 : g t₀ = 0 := by simp [g]
  rw [hg0, zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [norm_nonneg (ψ t - ψ t₀), sq_nonneg ‖ψ t - ψ t₀‖]))

private lemma hasDerivWithinAt_aggLocalMap {N n M : ℕ}
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (hq : ∀ i, DifferentiableAt ℝ (q i) (x t i)) :
    HasDerivWithinAt (fun u ↦ aggLocalMap q (x u))
      (WithLp.toLp 2 fun i ↦ fderiv ℝ (q i) (x t i) (v i)) s t := by
  rw [hasDerivWithinAt_piLp_iff]; intro i
  simpa only [Function.comp_def, aggLocalMap_apply, PiLp.toLp_apply] using
    (hq i).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_piLp_iff.mp hx i)

private lemma hasDerivWithinAt_aggConsensusVec_aggTerm {N n M : ℕ}
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (hq : ∀ i, DifferentiableAt ℝ (q i) (x t i)) :
    HasDerivWithinAt (fun u ↦ aggConsensusVec (N := N) (aggTerm q (x u)))
      (aggConsensusVec ((N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q i) (x t i) (v i))) s t := by
  have hsum : HasDerivWithinAt (fun u ↦ ∑ i : Fin N, q i (x u i))
      (∑ i : Fin N, fderiv ℝ (q i) (x t i) (v i)) s t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hq i).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_piLp_iff.mp hx i)
  have hQ : HasDerivWithinAt (fun u ↦ aggTerm q (x u))
      ((N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q i) (x t i) (v i)) s t :=
    (hsum.const_smul (N : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ aggTerm_def q (x u)) (aggTerm_def q (x t))
  rw [hasDerivWithinAt_piLp_iff]
  exact fun _ ↦ by simpa only [aggConsensusVec_apply] using hQ

end PrivateHelpers

/-! ### 1. Quadratic Programming Equivalence -/

section QuadraticProgramming

variable {N n M : ℕ}

/-- Equivalent quadratic-programming formulation of the projected update in Algorithm 1. -/
theorem eq_hilbertProjection_iff_isMinOn_qp
    {K : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i))
    (hK_conv : ∀ i, Convex ℝ (K i))
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (β₁ : ℝ) (x p : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    p = GameTheory.hilbertProjection (GameTheory.piLpStrategySet K)
          (GameTheory.nonempty_piLpStrategySet hK_ne)
          (GameTheory.isComplete_piLpStrategySet_of_isComplete hK_comp)
          (GameTheory.convex_piLpStrategySet hK_conv) (x - β₁ • aggExtendedMap f q x ζ) ↔
      ∀ i, p i ∈ K i ∧
        IsMinOn (fun y ↦ ‖(x i - β₁ • aggExtendedMapCoord f q i (x i) (ζ i)) - y‖ ^ 2)
          (K i) (p i) := by
  rw [GameTheory.hilbertProjection_piLpStrategySet hK_ne hK_comp hK_conv, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, aggExtendedMap_apply]
  exact GameTheory.eq_hilbertProjection_iff_isMinOn_norm_sq (hK_ne i) (hK_comp i) (hK_conv i)

/-- Polyhedral quadratic-programming specialization for halfspace strategy sets
`{y : EuclideanSpace ℝ (Fin n) | ∀ j, inner ℝ (B i j) y ≤ b i j}`. -/
theorem eq_hilbertProjection_polyhedron_iff_isMinOn_qp {m : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (m i) → EuclideanSpace ℝ (Fin n)) (b : ∀ i : Fin N, Fin (m i) → ℝ)
    (hK_ne : ∀ i, {y : EuclideanSpace ℝ (Fin n) | ∀ j, inner ℝ (B i j) y ≤ b i j}.Nonempty)
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (β₁ : ℝ) (x p : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)))
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    p = GameTheory.hilbertProjection
          (GameTheory.piLpStrategySet fun i ↦
            {y : EuclideanSpace ℝ (Fin n) | ∀ j, inner ℝ (B i j) y ≤ b i j})
          (GameTheory.nonempty_piLpStrategySet hK_ne)
          (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦
            GameTheory.isComplete_polyhedron (B i) (b i))
          (GameTheory.convex_piLpStrategySet fun i ↦ GameTheory.convex_polyhedron (B i) (b i))
          (x - β₁ • aggExtendedMap f q x ζ) ↔
      ∀ i, (∀ j, inner ℝ (B i j) (p i) ≤ b i j) ∧
        IsMinOn (fun y ↦ ‖(x i - β₁ • aggExtendedMapCoord f q i (x i) (ζ i)) - y‖ ^ 2)
          {y : EuclideanSpace ℝ (Fin n) | ∀ j, inner ℝ (B i j) y ≤ b i j} (p i) :=
  eq_hilbertProjection_iff_isMinOn_qp hK_ne
    (fun i ↦ GameTheory.isComplete_polyhedron (B i) (b i))
    (fun i ↦ GameTheory.convex_polyhedron (B i) (b i)) f q β₁ x p ζ

end QuadraticProgramming

/-! ### 2. Laplacian Identities, Forward Invariance, and `(x, ζ)` ↔ `(x, σ)` Equivalence -/

section InvarianceAndEquivalence

variable {N n M : ℕ} {K : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {β₁ β₂ t₀ : ℝ}

/-- Pointwise formula for `(L ⊗ I_M) ζ` in terms of adjacency weights `A i j`. -/
theorem aggOutLaplacianAction_eq_sum_sub (A : Matrix (Fin N) (Fin N) ℝ)
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) (i : Fin N) :
    aggOutLaplacianAction A ζ i = ∑ j : Fin N, A i j • (ζ i - ζ j) := by
  rw [aggOutLaplacianAction_apply]
  have h1 : (∑ j : Fin N, A.outLaplacian i j • ζ j) =
      A.outWeight i • ζ i - ∑ j : Fin N, A i j • ζ j := by
    simp [Matrix.outLaplacian_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]
  have h2 : (∑ j : Fin N, A i j • (ζ i - ζ j)) =
      A.outWeight i • ζ i - ∑ j : Fin N, A i j • ζ j := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Matrix.outWeight_def]
  rw [h1, h2]

@[simp] theorem aggOutLaplacianAction_add (A : Matrix (Fin N) (Fin N) ℝ)
    (ζ₁ ζ₂ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    aggOutLaplacianAction A (ζ₁ + ζ₂) =
      aggOutLaplacianAction A ζ₁ + aggOutLaplacianAction A ζ₂ := by
  ext i k; simp [aggOutLaplacianAction_apply, smul_add, Finset.sum_add_distrib]

@[simp] theorem aggOutLaplacianAction_sub (A : Matrix (Fin N) (Fin N) ℝ)
    (ζ₁ ζ₂ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    aggOutLaplacianAction A (ζ₁ - ζ₂) =
      aggOutLaplacianAction A ζ₁ - aggOutLaplacianAction A ζ₂ := by
  ext i k; simp [aggOutLaplacianAction_apply, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem aggOutLaplacianAction_zero (A : Matrix (Fin N) (Fin N) ℝ) :
    aggOutLaplacianAction (M := M) A 0 = 0 := by ext i k; simp [aggOutLaplacianAction_apply]

/-- `(L ⊗ I_M) (1_N ⊗ v) = 0` for any weight matrix `A` and `v : EuclideanSpace ℝ (Fin M)`. -/
@[simp] theorem aggOutLaplacianAction_aggConsensusVec (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) : aggOutLaplacianAction A (aggConsensusVec (N := N) v) = 0 := by
  refine PiLp.ext fun i ↦ ?_; rw [aggOutLaplacianAction_eq_sum_sub]; simp [aggConsensusVec_apply]

/-- Under weight balance, `∑ i, (aggOutLaplacianAction A ζ) i = 0`. -/
theorem sum_aggOutLaplacianAction_eq_zero_of_isWeightBalanced (hbal : A.IsWeightBalanced)
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    ∑ i : Fin N, aggOutLaplacianAction A ζ i = 0 := by
  simp_rw [aggOutLaplacianAction_eq_sum_sub, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ← Matrix.outWeight_def]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, A i j • ζ j) = ∑ j : Fin N, A.inWeight j • ζ j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, ← Matrix.inWeight_def]
  rw [hswap, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hbal.outWeight_eq_inWeight i]

/-- For `0 < N`, `aggConsensusFDerivDiff q x v` sums to `0`. -/
theorem sum_aggConsensusFDerivDiff_eq_zero (hN : 0 < N)
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x v : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    ∑ i : Fin N, aggConsensusFDerivDiff q x v i = 0 := by
  simp only [aggConsensusFDerivDiff_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [nsmul_inv_smul_cancel hN, sub_self]

/-- Kernel characterization of `aggOutLaplacianAction A` for strongly connected, nonnegative,
weight-balanced `A` and `0 < N`. -/
theorem aggOutLaplacianAction_eq_zero_iff_exists_aggConsensusVec (hN : 0 < N)
    (hAnn : A.IsNonnegWeightMatrix) (hAbal : A.IsWeightBalanced) (hAconn : A.IsStronglyConnected)
    (ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) :
    aggOutLaplacianAction A ζ = 0 ↔ ∃ v : EuclideanSpace ℝ (Fin M), ζ = aggConsensusVec v := by
  refine ⟨fun h0 ↦ ?_, fun ⟨v, hv⟩ ↦ by rw [hv, aggOutLaplacianAction_aggConsensusVec]⟩
  have hinner : ∑ i : Fin N, ⟪ζ i, ∑ j : Fin N, A i j • (ζ i - ζ j)⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [← aggOutLaplacianAction_eq_sum_sub, h0, PiLp.zero_apply, inner_zero_right]
  rw [Matrix.sum_inner_dirichlet_eq hAbal, mul_eq_zero,
    or_iff_right (inv_ne_zero two_ne_zero)] at hinner
  have hall := (Matrix.sum_mul_norm_sub_sq_eq_zero_iff hAnn.apply_nonneg hAconn ζ).mp hinner
  exact ⟨ζ ⟨0, hN⟩, PiLp.ext fun i ↦ by simpa [aggConsensusVec_apply] using hall i ⟨0, hN⟩⟩

/-- Vector-valued Rayleigh quotient lower bound on `⟪σ, aggOutLaplacianAction A σ⟫` for
zero-sum consensus error `σ`. -/
theorem symOutLaplacianGap_mul_norm_sq_le_inner_aggOutLaplacianAction
    (hAnn : A.IsNonnegWeightMatrix) (hAbal : A.IsWeightBalanced)
    {σ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))} (hσ : ∑ i : Fin N, σ i = 0) :
    A.outLaplacianSymGap * ‖σ‖ ^ 2 ≤ ⟪σ, aggOutLaplacianAction A σ⟫ := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
  exact (Matrix.outLaplacianSymGap_mul_sum_norm_sq_le_euclidean hAnn.apply_nonneg hAbal
    hσ).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [aggOutLaplacianAction_eq_sum_sub])

/-- Any zero-sum vector in the kernel of `aggOutLaplacianAction A` vanishes (`N = 1` and
`2 ≤ N`). -/
theorem eq_zero_of_aggOutLaplacianAction_eq_zero_of_sum_eq_zero (hN : 0 < N)
    (hAnn : A.IsNonnegWeightMatrix) (hAbal : A.IsWeightBalanced) (hAconn : A.IsStronglyConnected)
    {σ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hL : aggOutLaplacianAction A σ = 0) (hσ : ∑ i : Fin N, σ i = 0) : σ = 0 := by
  obtain ⟨v, rfl⟩ := (aggOutLaplacianAction_eq_zero_iff_exists_aggConsensusVec hN hAnn hAbal
    hAconn σ).mp hL
  simp only [aggConsensusVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hσ
  have hv0 : v = 0 := by
    have hsm : ((N : ℝ)⁻¹ * (N : ℝ)) • v = 0 := by
      rw [← smul_smul, Nat.cast_smul_eq_nsmul ℝ N, hσ, smul_zero]
    rwa [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul] at hsm
  ext i k; simp [aggConsensusVec_apply, hv0]

/-- Invariant manifold `S_K := {(x, σ) | x ∈ piLpStrategySet K ∧ ∑ i, σ i = 0}` for Section 4
dynamics. -/
def aggInvariantSet (K : Fin N → Set (EuclideanSpace ℝ (Fin n))) :
    Set (WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))) :=
  {z | z.fst ∈ GameTheory.piLpStrategySet K ∧ ∑ i : Fin N, z.snd i = 0}

/-- Definitional unfolding of `aggInvariantSet`. -/
theorem aggInvariantSet_def (K : Fin N → Set (EuclideanSpace ℝ (Fin n))) :
    aggInvariantSet (M := M) K =
      {z | z.fst ∈ GameTheory.piLpStrategySet K ∧ ∑ i : Fin N, z.snd i = 0} := by rfl

/-- Membership characterization for `aggInvariantSet`. -/
@[simp, grind =] theorem mem_aggInvariantSet_iff
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))} :
    z ∈ aggInvariantSet K ↔
      z.fst ∈ GameTheory.piLpStrategySet K ∧ ∑ i : Fin N, z.snd i = 0 := by rfl

/-- Monotonicity of `aggInvariantSet` under coordinatewise inclusion `K i ⊆ Ω i`. -/
theorem aggInvariantSet_mono {Ω : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ∀ i, K i ⊆ Ω i) :
    aggInvariantSet (M := M) K ⊆ aggInvariantSet Ω := fun _ ⟨hx, hσ⟩ ↦
  ⟨fun i ↦ hsub i (hx i), hσ⟩

/-- When `N = 1`, any element of `aggInvariantSet K` has zero consensus-error component. -/
theorem eq_zero_snd_of_mem_aggInvariantSet_fin_one (hN : N = 1)
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz : z ∈ aggInvariantSet K) : z.snd = 0 := by
  subst hN; have hsum : z.snd 0 = 0 := by simpa using hz.2
  ext i k; fin_cases i; simp [hsum]

/-- Forward invariance of `GameTheory.piLpStrategySet K` along `aggStepX` trajectories. -/
theorem mem_piLpStrategySet_of_hasDerivWithinAt_aggStepX
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hx_cont : ContinuousOn x (Ici t₀))
    (hxd : ∀ t ≥ t₀,
      HasDerivWithinAt x (aggStepX K hK_ne hK_comp hK_conv f q β₁ (x t) (ζ t)) (Ici t) t)
    (hx₀ : x t₀ ∈ GameTheory.piLpStrategySet K) :
    ∀ t ≥ t₀, x t ∈ GameTheory.piLpStrategySet K :=
  mem_convex_of_hasDerivWithinAt_sub_self (GameTheory.nonempty_piLpStrategySet hK_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete hK_comp)
    (GameTheory.convex_piLpStrategySet hK_conv) hx_cont
    (fun t ht ↦ ⟨_, GameTheory.hilbertProjection_mem _ _ _ _ _, by
      rw [← aggStepX_def]; exact hxd t ht⟩) hx₀

/-- Conservation of `∑ i, (ζ t i - q i (x t i))` along trajectories of `aggAlgorithmRHS` when
`A.IsWeightBalanced`. -/
theorem sum_sub_aggLocalMap_const_of_aggAlgorithmRHS
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hq : ∀ i, ContDiff ℝ 1 (q i)) (hAbal : A.IsWeightBalanced)
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hx_cont : ContinuousOn x (Ici t₀)) (hζ_cont : ContinuousOn ζ (Ici t₀))
    (hsol : ∀ t ≥ t₀, HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
      (aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (WithLp.toLp 2 (x t, ζ t))) (Ici t) t) :
    ∀ t ≥ t₀, ∑ i : Fin N, (ζ t i - q i (x t i)) = ∑ i : Fin N, (ζ t₀ i - q i (x t₀ i)) := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ ∑ i : Fin N, (ζ t i - q i (x t i))
  have hψ_cont : ContinuousOn ψ (Ici t₀) := continuousOn_sum_fin fun i _ ↦
    ((PiLp.continuous_apply 2 _ i).comp_continuousOn hζ_cont).sub
      ((hq i).continuous.comp_continuousOn
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont))
  refine hasDerivWithinAt_const_of_hasDerivWithinAt_zero hψ_cont fun t ht ↦ ?_
  have hst := hsol t ht
  rw [aggAlgorithmRHS_def, hasDerivWithinAt_withLp_prod_iff] at hst
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd] at hst
  have hdiff : HasDerivWithinAt (fun u ↦ ζ u - aggLocalMap q (x u))
      ((-β₂) • aggOutLaplacianAction A (ζ t)) (Ici t) t := by
    convert hst.2.sub (hasDerivWithinAt_aggLocalMap hst.1
      fun i ↦ (hq i).differentiable one_ne_zero (x t i)) using 1
    rw [add_sub_cancel_right]
  have hsum : HasDerivWithinAt ψ
      (∑ i : Fin N, ((-β₂) • aggOutLaplacianAction A (ζ t)) i) (Ici t) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ by
      simpa only [PiLp.sub_apply, aggLocalMap_apply] using hasDerivWithinAt_piLp_iff.mp hdiff i
  have h0 : ∑ i : Fin N, ((-β₂) • aggOutLaplacianAction A (ζ t)) i = 0 := by
    simp_rw [PiLp.smul_apply, ← Finset.smul_sum,
      sum_aggOutLaplacianAction_eq_zero_of_isWeightBalanced hAbal (ζ t), smul_zero]
  rwa [h0] at hsum

/-- Consensus-mean conservation along solutions of `aggAlgorithmRHS` when
`∑ i, ζ t₀ i = ∑ i, q i (x t₀ i)`. -/
theorem consensusMean_of_aggAlgorithmRHS (hN : 0 < N)
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hq : ∀ i, ContDiff ℝ 1 (q i)) (hAbal : A.IsWeightBalanced)
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hx_cont : ContinuousOn x (Ici t₀)) (hζ_cont : ContinuousOn ζ (Ici t₀))
    (hsol : ∀ t ≥ t₀, HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
      (aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (WithLp.toLp 2 (x t, ζ t))) (Ici t) t)
    (hinit : ∑ i : Fin N, ζ t₀ i = ∑ i : Fin N, q i (x t₀ i)) :
    ∀ t ≥ t₀, (N : ℝ)⁻¹ • ∑ i : Fin N, ζ t i = aggTerm q (x t) ∧
      ∑ i : Fin N, (ζ t - aggConsensusVec (N := N) (aggTerm q (x t))) i = 0 := by
  intro t ht
  have hcon := sum_sub_aggLocalMap_const_of_aggAlgorithmRHS hK_ne hK_comp hK_conv hq hAbal
    hx_cont hζ_cont hsol t ht
  simp only [Finset.sum_sub_distrib, hinit, sub_self] at hcon
  have hsum_eq : ∑ i : Fin N, ζ t i = ∑ i : Fin N, q i (x t i) := sub_eq_zero.mp hcon
  refine ⟨by rw [aggTerm_def, hsum_eq], ?_⟩
  simp only [PiLp.sub_apply, aggConsensusVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, aggTerm_def, hsum_eq]
  rw [nsmul_inv_smul_cancel hN, sub_self]

/-- Exact derivative equivalence between Algorithm 1 in `(x, ζ)` coordinates and
the transformed dynamics in `(x, σ)` coordinates (`σ = ζ - 1_N ⊗ Q(x)`). -/
theorem hasDerivWithinAt_aggAlgorithmRHS_iff_aggSystemRHS
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    {s : Set ℝ} {t : ℝ} (hq : ∀ i, DifferentiableAt ℝ (q i) (x t i)) :
    let σ := fun u ↦ ζ u - aggConsensusVec (N := N) (aggTerm q (x u))
    HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
        (aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (WithLp.toLp 2 (x t, ζ t))) s t ↔
      HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, σ u))
        (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (WithLp.toLp 2 (x t, σ t))) s t := by
  intro σ
  have hζ_eq : ∀ u, aggConsensusVec (N := N) (aggTerm q (x u)) + σ u = ζ u := fun u ↦ by
    dsimp [σ]; abel
  rw [aggAlgorithmRHS_def, aggSystemRHS_def, hasDerivWithinAt_withLp_prod_iff,
    hasDerivWithinAt_withLp_prod_iff]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]; rw [hζ_eq t]
  refine and_congr_right fun hxt ↦ ?_
  have hQ := hasDerivWithinAt_aggConsensusVec_aggTerm hxt hq
  have hL : aggOutLaplacianAction A (ζ t) = aggOutLaplacianAction A (σ t) := by
    rw [← hζ_eq t, aggOutLaplacianAction_add, aggOutLaplacianAction_aggConsensusVec, zero_add]
  refine ⟨fun hζt ↦ ?_, fun hσt ↦ ?_⟩
  · convert hζt.sub hQ using 1; rw [hL, aggConsensusFDerivDiff_def, add_sub_assoc]
  · refine ((hσt.add hQ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [σ]; abel)
      (by dsimp [σ]; abel)).congr_deriv ?_
    rw [hL, aggConsensusFDerivDiff_def, add_assoc, sub_add_cancel]

/-- Equivalence between Algorithm 1 with `ϕ t = ζ t - aggLocalMap q (x t)` and
`aggAlgorithmRHS`. -/
theorem hasDerivWithinAt_aggAlgorithmRHS_iff_phi
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {x : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : ℝ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    {s : Set ℝ} {t : ℝ} (hq : ∀ i, DifferentiableAt ℝ (q i) (x t i)) :
    let ϕ := fun u ↦ ζ u - aggLocalMap q (x u)
    HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
        (aggAlgorithmRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (WithLp.toLp 2 (x t, ζ t))) s t ↔
      HasDerivWithinAt x (aggStepX K hK_ne hK_comp hK_conv f q β₁ (x t) (ζ t)) s t ∧
        HasDerivWithinAt ϕ ((-β₂) • aggOutLaplacianAction A (ζ t)) s t := by
  intro ϕ
  rw [aggAlgorithmRHS_def, hasDerivWithinAt_withLp_prod_iff]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  refine and_congr_right fun hxt ↦ ?_
  have hqd := hasDerivWithinAt_aggLocalMap hxt hq
  refine ⟨fun hζ ↦ by convert hζ.sub hqd using 1; rw [add_sub_cancel_right],
    fun hϕ ↦ (hϕ.add hqd).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp [ϕ]; abel)
      (by dsimp [ϕ]; abel)⟩

/-- Forward invariance of `aggInvariantSet K` along any solution of `aggSystemRHS`. -/
theorem aggSystemRHS_invariant_of_hasDerivWithinAt (hN : 0 < N)
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsComplete (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    (hAbal : A.IsWeightBalanced)
    {z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z
      (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (z t)) (Ici t) t)
    (hz₀ : z t₀ ∈ aggInvariantSet K) : ∀ t ≥ t₀, z t ∈ aggInvariantSet K := by
  have hx_mem := mem_piLpStrategySet_of_hasDerivWithinAt_aggStepX hK_ne hK_comp hK_conv
    ((WithLp.fstL 2 ℝ _ _).continuous.comp_continuousOn hz_cont) (fun t ht ↦ by
      have h : HasDerivWithinAt (fun u ↦ (z u).fst)
          (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (z t)).fst (Ici t) t := by
        convert (WithLp.fstL 2 ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t (hzd t ht) <;> rfl
      rwa [aggSystemRHS_fst] at h) hz₀.1
  let ψ : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ ∑ i : Fin N, (z t).snd i
  have hψ_cont : ContinuousOn ψ (Ici t₀) := continuousOn_sum_fin fun i _ ↦
    (PiLp.continuous_apply 2 _ i).comp_continuousOn
      ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hz_cont)
  have hψ_const := hasDerivWithinAt_const_of_hasDerivWithinAt_zero hψ_cont fun t ht ↦ by
    have hσ : HasDerivWithinAt (fun u ↦ (z u).snd)
        (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (z t)).snd (Ici t) t := by
      convert (WithLp.sndL 2 ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t (hzd t ht) <;> rfl
    have hsum : HasDerivWithinAt ψ
        (∑ i : Fin N, (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (z t)).snd i) (Ici t) t :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hasDerivWithinAt_piLp_iff.mp hσ i
    have h0 : ∑ i : Fin N,
        (aggSystemRHS K hK_ne hK_comp hK_conv f q A β₁ β₂ (z t)).snd i = 0 := by
      simp_rw [aggSystemRHS_snd, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
        ← Finset.smul_sum, sum_aggOutLaplacianAction_eq_zero_of_isWeightBalanced hAbal,
        smul_zero, sum_aggConsensusFDerivDiff_eq_zero hN, add_zero]
    rwa [h0] at hsum
  exact fun t ht ↦ ⟨hx_mem t ht, by simpa [ψ, hz₀.2] using hψ_const t ht⟩

end InvarianceAndEquivalence

/-! ### 3. Equilibrium Characterization: Lemma `\label{l10}` -/

section EquilibriumCharacterization

variable {N n M : ℕ} {Ω K : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Equilibrium characterization of `aggSystemRHS` on `∑ i, σ i = 0`, valid for
both `N = 1` and `2 ≤ N`. -/
theorem aggSystemRHS_eq_zero_iff (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) (hN : 0 < N)
    (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hK_conv : ∀ i, Convex ℝ (K i)) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {σ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))} (hσ : ∑ i : Fin N, σ i = 0) :
    aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (x, σ)) = 0 ↔
      x = aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv ∧ σ = 0 := by
  let xStar := aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv
  have hdiff0 : ∀ y, aggConsensusFDerivDiff q y 0 = 0 := fun _ ↦ by
    ext i k; simp [aggConsensusFDerivDiff_apply]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hfst : aggStepX K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q β₁ x
        (aggConsensusVec (aggTerm q x) + σ) = 0 := by
      have hf := congrArg WithLp.fst h0
      rwa [aggSystemRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.zero_fst] at hf
    have hsnd : (-β₂) • aggOutLaplacianAction A σ = 0 := by
      have hs := congrArg WithLp.snd h0
      rwa [aggSystemRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hfst, hdiff0, add_zero,
        WithLp.zero_snd] at hs
    have hσ0 : σ = 0 := eq_zero_of_aggOutLaplacianAction_eq_zero_of_sum_eq_zero hN
      h.hA_nn h.hA_bal h.hA_conn ((smul_eq_zero.mp hsnd).resolve_left (neg_ne_zero.mpr hβ₂.ne')) hσ
    subst hσ0
    rw [add_zero, aggStepX_def, aggExtendedMap_aggConsensusVec
      (fun i ↦ (h.hf_c1 i).differentiable one_ne_zero _)
      (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero _), sub_eq_zero] at hfst
    have hvi := (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
      (GameTheory.nonempty_piLpStrategySet hK_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet hK_conv) hβ₁).mpr hfst
    exact ⟨aggUniqueNE_eq h hK_sub hK_ne hK_comp hK_conv
      ((isAggNashEquilibrium_iff_vi h hK_sub hK_conv).mpr hvi), rfl⟩
  · rintro ⟨rfl, rfl⟩
    have hproj := (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
      (GameTheory.nonempty_piLpStrategySet hK_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hK_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet hK_conv) hβ₁).mp
        (aggUniqueNE_isVI h hK_sub hK_ne hK_comp hK_conv)
    have hv : aggStepX K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q β₁ xStar
        (aggConsensusVec (aggTerm q xStar) + 0) = 0 := by
      rw [add_zero, aggStepX_def, aggExtendedMap_aggConsensusVec
        (fun i ↦ (h.hf_c1 i).differentiable one_ne_zero _)
        (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero _), hproj, sub_self]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (xStar, 0))).fst = 0
      rw [aggSystemRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd]; exact hv
    · change (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (xStar, 0))).snd = 0
      rw [aggSystemRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hv, hdiff0,
        aggOutLaplacianAction_zero, smul_zero, add_zero]

/-- Equilibrium characterization of `aggAlgorithmRHS` under the
consensus-mean invariant `(N : ℝ)⁻¹ • ∑ i, ζ i = aggTerm q x`. -/
theorem aggAlgorithmRHS_eq_zero_iff_of_consensusMean
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hN : 0 < N) (hK_sub : ∀ i, K i ⊆ Ω i) (hK_ne : ∀ i, (K i).Nonempty)
    (hK_comp : ∀ i, IsCompact (K i)) (hK_conv : ∀ i, Convex ℝ (K i))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    {ζ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))}
    (hmean : (N : ℝ)⁻¹ • ∑ i : Fin N, ζ i = aggTerm q x) :
    aggAlgorithmRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (x, ζ)) = 0 ↔
      x = aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv ∧
        ζ = aggConsensusVec (aggTerm q (aggUniqueNE K h hK_sub hK_ne hK_comp hK_conv)) := by
  let σ := ζ - aggConsensusVec (N := N) (aggTerm q x)
  have hσ_sum : ∑ i : Fin N, σ i = 0 := by
    simp only [σ, PiLp.sub_apply, aggConsensusVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← hmean]
    rw [nsmul_inv_smul_cancel hN, sub_self]
  have hζ : aggConsensusVec (N := N) (aggTerm q x) + σ = ζ := by dsimp [σ]; abel
  have hL : aggOutLaplacianAction A ζ = aggOutLaplacianAction A σ := by
    rw [← hζ, aggOutLaplacianAction_add, aggOutLaplacianAction_aggConsensusVec, zero_add]
  have hdiff0 : aggConsensusFDerivDiff q x 0 = 0 := by ext i k; simp [aggConsensusFDerivDiff_apply]
  have heq : aggAlgorithmRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (x, ζ)) = 0 ↔
      aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
        (WithLp.toLp 2 (x, σ)) = 0 := by
    constructor <;> intro hz
    · have hv : aggStepX K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q β₁ x ζ = 0 := by
        have hf := congrArg WithLp.fst hz
        rwa [aggAlgorithmRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.zero_fst] at hf
      have hsnd : (-β₂) • aggOutLaplacianAction A ζ = 0 := by
        have hs := congrArg WithLp.snd hz
        rw [aggAlgorithmRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hv, WithLp.zero_snd] at hs
        have h0q : (WithLp.toLp 2 fun i : Fin N ↦ fderiv ℝ (q i) (x i)
          ((0 : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) i)) = 0 := by ext i k; simp
        rwa [h0q, add_zero] at hs
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
          (WithLp.toLp 2 (x, σ))).fst = 0
        rw [aggSystemRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd, hζ]; exact hv
      · change (aggSystemRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
          (WithLp.toLp 2 (x, σ))).snd = 0
        rw [aggSystemRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hζ, hv, hdiff0, add_zero, ← hL]
        exact hsnd
    · have hv : aggStepX K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q β₁ x ζ = 0 := by
        have hf := congrArg WithLp.fst hz
        rwa [aggSystemRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd, hζ, WithLp.zero_fst] at hf
      have hsnd : (-β₂) • aggOutLaplacianAction A σ = 0 := by
        have hs := congrArg WithLp.snd hz
        rwa [aggSystemRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hζ, hv, hdiff0, add_zero,
          WithLp.zero_snd] at hs
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change (aggAlgorithmRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
          (WithLp.toLp 2 (x, ζ))).fst = 0
        rw [aggAlgorithmRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd]; exact hv
      · change (aggAlgorithmRHS K hK_ne (fun i ↦ (hK_comp i).isComplete) hK_conv f q A β₁ β₂
          (WithLp.toLp 2 (x, ζ))).snd = 0
        rw [aggAlgorithmRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hv, hL, hsnd, zero_add]
        ext i k; simp
  rw [heq, aggSystemRHS_eq_zero_iff h hN hK_sub hK_ne hK_comp hK_conv hβ₁ hβ₂ hσ_sum]
  exact ⟨fun ⟨hx, hσ0⟩ ↦ ⟨hx, by have := sub_eq_zero.mp hσ0; rwa [hx] at this⟩,
    fun ⟨hx, hζ0⟩ ↦ ⟨hx, by dsimp only [σ]; rw [hx, hζ0, sub_self]⟩⟩

private lemma finTwo_counterexample_game :
    ∃ (Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (q : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 2) (Fin 2) ℝ)
      (h : IsAggGameAssumption Ω f q A (fun _ ↦ 1) 1 1 1 1),
      aggUniqueNE Ω h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv = 0 ∧
      (∀ x, aggTerm q x = 0) ∧
      (∀ c : EuclideanSpace ℝ (Fin 1), ‖c‖ ≤ 1 →
        let zvec := aggConsensusVec (N := 2) c
        zvec ∈ GameTheory.piLpStrategySet Ω ∧
          aggAlgorithmRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
            (WithLp.toLp 2 (zvec, zvec)) = 0 ∧
          aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
            (WithLp.toLp 2 (zvec, zvec)) = 0) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Fin 2 → Set E := fun _ ↦ Metric.closedBall (0 : E) 1
  let f : Fin 2 → E → E → ℝ := fun _ y w ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - ⟪y, w⟫
  let q : Fin 2 → E → E := fun _ _ ↦ 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hQ0 : ∀ x, aggTerm q x = 0 := fun _ ↦ by simp [aggTerm_def, q]
  have hf_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (Function.uncurry (f i)) := fun _ ↦
    (contDiff_const.mul ((ContinuousLinearMap.fst ℝ E E).contDiff.norm_sq ℝ)).sub
      ((ContinuousLinearMap.fst ℝ E E).contDiff.inner ℝ (ContinuousLinearMap.snd ℝ E E).contDiff)
  have hgrad_f : ∀ (i : Fin 2) (y w : E), gradient (fun u ↦ f i u w) y = y - w := fun _ y w ↦ by
    have h1 : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ y) y :=
      ((hasFDerivAt_id y).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)
    have h2 : HasFDerivAt (fun u : E ↦ ⟪u, w⟫) (innerSL ℝ w) y :=
      (innerSL ℝ w).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (real_inner_comm u w).symm)
    exact (hasGradientAt_iff_hasFDerivAt.mpr ((h1.sub h2).congr_fderiv (by ext v; simp))).gradient
  have hU_eq : ∀ x ζ, aggExtendedMap f q x ζ = x - ζ := fun x ζ ↦ by
    refine PiLp.ext fun i ↦ ?_
    have hqi : fderiv ℝ (q i) (x i) = 0 := by simp [q]
    rw [PiLp.sub_apply, aggExtendedMap_apply, aggExtendedMapCoord_def, hqi]
    simpa using hgrad_f i (x.ofLp i) (ζ.ofLp i)
  have hF_eq : ∀ x, aggPseudoGrad f q x = x := fun x ↦ by
    rw [← aggExtendedMap_aggConsensusVec (fun i ↦ (hf_c1 i).differentiable one_ne_zero _)
      (fun _ ↦ contDiff_const.differentiable one_ne_zero _), hU_eq, hQ0]
    ext i k; simp [aggConsensusVec_apply]
  have h : IsAggGameAssumption Ω f q A (fun _ ↦ 1) 1 1 1 1 :=
    { hΩ_ne := fun _ ↦ ⟨0, by simp [Ω]⟩, hΩ_comp := fun _ ↦ isCompact_closedBall _ _
      hΩ_conv := fun _ ↦ convex_closedBall _ _, hf_c1 := hf_c1, hq_c1 := fun _ ↦ contDiff_const
      hκ_pos := one_pos, hc₁_pos := one_pos, hc₂_pos := one_pos, hc₃_pos := one_pos
      hF_strong := fun x _ y _ ↦ by rw [hF_eq, hF_eq, real_inner_self_eq_norm_sq, one_mul]
      hU_lip_x := fun ζ x₁ _ x₂ _ ↦ by rw [hU_eq, hU_eq, sub_sub_sub_cancel_right, one_mul]
      hU_lip_ζ := fun x _ ζ₁ ζ₂ ↦ by
        rw [hU_eq, hU_eq, show (x - ζ₁) - (x - ζ₂) = -(ζ₁ - ζ₂) by abel, norm_neg, one_mul]
      hq_lip := fun _ _ _ _ _ ↦ by simp [q]
      hJ_lip := fun i ↦ ⟨zero_le_one, fun x hx y hy ↦ by
        have hxi : ‖x i‖ ≤ 1 := by simpa [Ω] using hx i
        have hyi : ‖y i‖ ≤ 1 := by simpa [Ω] using hy i
        simp only [aggPayoff_def, f, hQ0, inner_zero_right, sub_zero, one_mul]
        rw [show (1 / 2 : ℝ) * ‖x i‖ ^ 2 - (1 / 2 : ℝ) * ‖y i‖ ^ 2 =
          (1 / 2 : ℝ) * (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖) by ring, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * |‖x i‖ + ‖y i‖| * |‖x i‖ - ‖y i‖|
            ≤ (1 / 2 : ℝ) * 2 * ‖x i - y i‖ := by
              gcongr
              · rw [abs_of_nonneg (by positivity)]; linarith
              · exact abs_norm_sub_norm_le _ _
          _ = ‖x i - y i‖ := by ring
          _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i⟩
      hA_nn := by
        rw [Matrix.isNonnegWeightMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [A]
      hA_bal := by
        rw [Matrix.isWeightBalanced_iff]; intro i; fin_cases i <;>
          simp [Matrix.outWeight_def, Matrix.inWeight_def, A]
      hA_conn := by
        rw [Matrix.isStronglyConnected_iff]; intro i j; fin_cases i <;> fin_cases j
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
        · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
        · exact Relation.ReflTransGen.refl }
  have hNE0 : aggUniqueNE Ω h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv = 0 := by
    symm; refine aggUniqueNE_eq h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv ?_
    rw [isAggNashEquilibrium_iff_vi h (fun _ ↦ Subset.rfl) h.hΩ_conv,
      GameTheory.isVariationalInequalitySol_iff]
    exact ⟨fun _ ↦ by simp [Ω], fun _ _ ↦ by rw [hF_eq]; simp⟩
  refine ⟨Ω, f, q, A, h, hNE0, hQ0, fun c hc ↦ ?_⟩
  let zvec := aggConsensusVec (N := 2) c
  have hz_mem : zvec ∈ GameTheory.piLpStrategySet Ω := fun _ ↦ by
    simpa [Ω, Metric.mem_closedBall, dist_zero_right, zvec, aggConsensusVec_apply] using hc
  have hstep0 : aggStepX Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q 1
      zvec zvec = 0 := by
    rw [aggStepX_def, hU_eq, sub_self, smul_zero, sub_zero,
      GameTheory.hilbertProjection_eq_self _ _ _ hz_mem, sub_self]
  have hstep_sys : aggStepX Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q 1
      zvec (aggConsensusVec (aggTerm q zvec) + zvec) = 0 := by
    have h0v : aggConsensusVec (N := 2) (0 : E) = 0 := by ext i k; simp [aggConsensusVec_apply]
    rwa [hQ0, h0v, zero_add]
  refine ⟨hz_mem, ?_, ?_⟩
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (aggAlgorithmRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
        (WithLp.toLp 2 (zvec, zvec))).fst = 0
      rw [aggAlgorithmRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd]; exact hstep0
    · change (aggAlgorithmRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
        (WithLp.toLp 2 (zvec, zvec))).snd = 0
      rw [aggAlgorithmRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hstep0,
        aggOutLaplacianAction_aggConsensusVec, smul_zero, zero_add]; ext i k; simp [q]
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
        (WithLp.toLp 2 (zvec, zvec))).fst = 0
      rw [aggSystemRHS_fst, WithLp.toLp_fst, WithLp.toLp_snd]; exact hstep_sys
    · change (aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
        (WithLp.toLp 2 (zvec, zvec))).snd = 0
      rw [aggSystemRHS_snd, WithLp.toLp_fst, WithLp.toLp_snd, hstep_sys,
        aggOutLaplacianAction_aggConsensusVec, smul_zero, zero_add]
      ext i k; simp [aggConsensusFDerivDiff_apply]

/-- Without `(N : ℝ)⁻¹ • ∑ i, ζ i = aggTerm q x`, `aggAlgorithmRHS` admits spurious fixed points
satisfying Standing Assumption 1 (`\label{l10}` erratum witness on `Fin 2`). -/
theorem spurious_aggAlgorithmRHS_eq_zero_without_invariant :
    ∃ (Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (q : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (ς : Fin 2 → ℝ) (κ c₁ c₂ c₃ : ℝ)
      (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
      (x ζ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))),
      aggAlgorithmRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1
          (WithLp.toLp 2 (x, ζ)) = 0 ∧
        x ≠ aggUniqueNE Ω h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv := by
  obtain ⟨Ω, f, q, A, h, hNE0, _, hstat⟩ := finTwo_counterexample_game
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hc_norm : ‖c‖ = 1 / 2 := by
    have hsq : ‖c‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [c]
    nlinarith [norm_nonneg c]
  obtain ⟨_, hRHS0, _⟩ := hstat c (by linarith)
  have hne : aggConsensusVec (N := 2) c ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u ↦ u 0 0) h0; simp [aggConsensusVec_apply, c] at this
  exact ⟨Ω, f, q, A, fun _ ↦ 1, 1, 1, 1, 1, h, _, _, hRHS0, by rwa [hNE0]⟩

/-- Off the zero-sum consensus-error manifold `aggInvariantSet Ω`, `aggSystemRHS` admits
arbitrarily close non-equilibrium stationary points `z` with `z.fst ∈ piLpStrategySet Ω`, so no
differentiable Lyapunov function can have strictly negative directional derivative along
`aggSystemRHS` on all of `{z | z.fst ∈ piLpStrategySet Ω ∧ ‖z - z*(Ω)‖ < r}`. -/
theorem exists_nonzero_equilibrium_off_aggInvariantSet :
    ∃ (Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (q : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 2) (Fin 2) ℝ)
      (h : IsAggGameAssumption Ω f q A (fun _ ↦ 1) 1 1 1 1),
      ∀ r : ℝ, 0 < r →
        ∃ z : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ×
            PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))),
          z.fst ∈ GameTheory.piLpStrategySet Ω ∧
          0 < ‖z - WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
            0)‖ ∧
          ‖z - WithLp.toLp 2 (aggUniqueNE Ω h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
            0)‖ < r ∧
          aggSystemRHS Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A 1 1 z = 0 := by
  obtain ⟨Ω, f, q, A, h, hNE0, _, hstat⟩ := finTwo_counterexample_game
  refine ⟨Ω, f, q, A, h, fun r hr ↦ ?_⟩
  let δ : ℝ := min (1 / 2) (r / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ_lt_r : 2 * δ < r := by
    have : δ ≤ r / 4 := min_le_right _ _
    linarith
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![δ]
  have hc_norm : ‖c‖ = δ := by
    have hsq : ‖c‖ ^ 2 = δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [c, Real.norm_of_nonneg hδ_pos.le]
    nlinarith [norm_nonneg c]
  obtain ⟨hz_mem, _, hsys0⟩ := hstat c (hc_norm ▸ hδ_le_one)
  let zvec := aggConsensusVec (N := 2) c
  let z := WithLp.toLp 2 (zvec, zvec)
  have hz_norm : ‖z‖ = 2 * δ := by
    have hzv_sq : ‖zvec‖ ^ 2 = 2 * δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [zvec, aggConsensusVec_apply, hc_norm]; ring
    have hz_sq : ‖z‖ ^ 2 = (2 * δ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp [z]; rw [hzv_sq]; ring
    nlinarith [norm_nonneg z]
  have hzStar0 : WithLp.toLp 2
      (aggUniqueNE Ω h (fun _ ↦ Subset.rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
        (0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) = 0 := by
    rw [hNE0]; exact WithLp.ofLp_injective 2 rfl
  refine ⟨z, hz_mem, ?_, ?_, hsys0⟩
  · rw [hzStar0, sub_zero, hz_norm]; positivity
  · rw [hzStar0, sub_zero, hz_norm]; exact hδ_lt_r

end EquilibriumCharacterization

end Papers.arxiv_2108_12142
