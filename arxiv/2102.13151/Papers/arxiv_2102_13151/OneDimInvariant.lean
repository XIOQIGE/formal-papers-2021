module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13151.EndemicEquilibrium
public import Papers.arxiv_2102_13151.SpectralInvariance

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# One-Dimensional Invariant Subspaces of NIMFA (Corollary 2)

This module formalizes Corollary 2 and Appendix D on $1$-dimensional invariant subspaces
$\mathcal{V} = \mathrm{span}\{y_1\}$ and exactness of $v_{\mathrm{apx}}(t) = c(t) v_\infty$
from Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on
networks: a geometric approach"* (`arXiv:2102.13151v1`), under standard Lean axioms:

* `corollary2_iff_invariant_one_dim`: under `NimfaAssumption1`–`NimfaAssumption4` and $R_0 > 1$,
  a $1$-dimensional subspace $\mathcal{V} = \mathrm{span}\{y_1\}$ with $\|y_1\|_2 = 1$ is
  NIMFA-invariant if and only if $\mathcal{V}_0 = \{0\}$, $y_1 = \pm v_\infty / \|v_\infty\|_2$,
  and $B$ is regular.
* `corollary2_v_apx_exact_iff`: sharp homogeneous-curing characterization of exactness of
  $v_{\mathrm{apx}}(t) = c(t) v_\infty$.
* `corollary2_erratum_counterexamples`: concrete witnesses showing failure of the unguarded
  "Furthermore" clause under heterogeneous curing rates on a regular $2$-node graph and for
  constant steady-state trajectories on the non-regular $3$-node path graph.
* `assumption2_not_implied_by_R0_gt_one`: refutation of the Section 3 claim (`main.tex:303`)
  that $R_0 > 1$ and irreducible $B$ imply `NimfaAssumption2 V` and $v_\infty \in \mathcal{V}$.

## Main declarations

* `Papers.«arxiv-2102.13151».corollary2_iff_invariant_one_dim`
* `Papers.«arxiv-2102.13151».corollary2_v_apx_exact_iff`
* `Papers.«arxiv-2102.13151».corollary2_erratum_counterexamples`
* `Papers.«arxiv-2102.13151».assumption2_not_implied_by_R0_gt_one`

## Source correspondence

* `\label{corollary:one_dimensional_solution}`, `\label{appendix:one_dimensional_solution}`
  (`main.tex:482-493, 1713-1725`): `corollary2_iff_invariant_one_dim`,
  `corollary2_v_apx_exact_iff`, `corollary2_erratum_counterexamples`
* Section 3, Assumption 2 justification (`main.tex:300-303`): `assumption2_not_implied_by_R0_gt_one`

## Formalization notes

* In Section 3 (`main.tex:303`), the text asserts that whenever $R_0 > 1$ and $B$ is irreducible,
  the positive endemic equilibrium $v_\infty$ belongs to the NIMFA-invariant set $\mathcal{V}$,
  so Assumption 2 (`NimfaAssumption2 V`) is always satisfied. On the $3$-node path graph
  `pathGraph3Adj` with $\delta \equiv 1/2$ ($R_0 = 2\sqrt{2} > 1$), the $1$-dimensional subspace
  $\mathcal{V} = \mathrm{span}\{(1, 0, -1)^T\} \subseteq \ker B$ satisfies Assumptions 1, 3, 4
  and `IsNimfaInvariantSubspace`, yet every $v \in \mathcal{V}$ has $v_1 = 0$, so
  `¬ NimfaAssumption2 V` and `endemicEquilibrium δ B ∉ V` (`assumption2_not_implied_by_R0_gt_one`).
* In Corollary 2 (`\label{corollary:one_dimensional_solution}`, `main.tex:488-490`), the
  "Furthermore" clause states that $v_{\mathrm{apx}}(t) = c(t) v_\infty$ is exact iff $B$ is
  regular and $v(0) = c(0) v_\infty$. As witnessed in `corollary2_erratum_counterexamples`,
  regularity of $B$ alone does not force $\delta_i$ homogeneous (e.g. $2$-node regular $B$ with
  $\delta = (1/4, 1/2)$ and $v(0) = \frac{1}{2} v_\infty$ exits $\mathrm{span}\{v_\infty\}$), and
  non-regular `pathGraph3Adj` with $\delta \equiv 1$ still admits the constant trajectory
  $v(t) = v_\infty \in \mathrm{span}\{v_\infty\}$.
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix Filter
open scoped RealInnerProductSpace

private theorem span_singleton_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (x : E) :
    Submodule.span ℝ ({c • x} : Set E) = Submodule.span ℝ ({x} : Set E) := le_antisymm
  (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (Submodule.smul_mem _ c
    (Submodule.mem_span_singleton_self x)))
  (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr
    ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩))

private theorem nimfaField_mem_of_trajectory_mem_Ici {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {v : ℝ → EuclideanSpace ℝ (Fin N)} (hv_sol : IsNimfaSolutionOn δ B v (Ici 0))
    (hmem : ∀ t ∈ Ici (0 : ℝ), v t ∈ V) :
    nimfaField δ B (v 0) ∈ V := by
  let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - V.starProjection
  have hQ0 (x : EuclideanSpace ℝ (Fin N)) : Q x = 0 ↔ x ∈ V := by
    change x - V.starProjection x = 0 ↔ x ∈ V
    rw [sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  have hd1 := Q.hasFDerivAt.comp_hasDerivWithinAt 0
    ((isNimfaSolutionOn_iff δ B v (Ici 0)).mp hv_sol 0 le_rfl)
  have hd2 : HasDerivWithinAt (fun t ↦ Q (v t)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin N))).congr
      (fun t ht ↦ (hQ0 (v t)).mpr (hmem t ht)) ((hQ0 (v 0)).mpr (hmem 0 le_rfl))
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 le_rfl
  exact (hQ0 _).mp ((hd1.derivWithin hu).symm.trans (hd2.derivWithin hu))

private theorem mem_span_endemicEquilibrium_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h2 : NimfaAssumption2 V) (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B) (hinv : IsNimfaInvariantSubspace δ B V) :
    endemicEquilibrium δ B ∈ V := by
  have : Nonempty (Fin N) :=
    Fin.pos_iff_nonempty.mp (pos_of_one_lt_nimfaBasicReproductionNumber hR0)
  obtain ⟨hδ_pos, hB_nn⟩ := (nimfaAssumption3_iff δ B).mp h3
  obtain ⟨_, hB_irr⟩ := (nimfaAssumption4_iff B).mp h4
  obtain ⟨v_pos, hv_pos_V, hv_pos⟩ := (nimfaAssumption2_iff V).mp h2
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v_pos i)
  have hM_pos : 0 < M := lt_of_lt_of_le (hv_pos (Classical.arbitrary (Fin N)))
    (Finset.le_sup' (fun i ↦ v_pos i) (Finset.mem_univ _))
  let v₀ : EuclideanSpace ℝ (Fin N) := M⁻¹ • v_pos
  have hv₀_Icc : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    simp only [v₀, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    refine ⟨mul_nonneg (inv_nonneg.mpr hM_pos.le) (hv_pos i).le, ?_⟩
    rw [← div_eq_inv_mul, div_le_one hM_pos]
    exact Finset.le_sup' (fun j ↦ v_pos j) (Finset.mem_univ i)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i₀) h0
    simp only [v₀, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
    exact (mul_pos (inv_pos.mpr hM_pos) (hv_pos i₀)).ne' hi
  obtain ⟨v, hv_init, hv_sol, _⟩ :=
    exists_nimfa_trajectory_Ici (fun i ↦ (hδ_pos i).le) hB_nn 0 hv₀_Icc
  exact (Submodule.isClosed_of_finiteDimensional V).mem_of_tendsto
    (tendsto_nimfa_endemicEquilibrium hδ_pos hB_irr hR0 hv_sol
      (hv_init ▸ hv₀_Icc) (hv_init ▸ hv₀_ne))
    (Eventually.mono (eventually_ge_atTop 0) fun t ht ↦
      mem_of_isNimfaInvariantSubspace hinv ht (hv_sol.continuousOn.mono Icc_subset_Ici_self)
        (hv_init ▸ V.smul_mem M⁻¹ hv_pos_V)
        (fun _ hs ↦ hv_sol.hasDerivAt_Ioi hs.1) t ⟨ht, le_rfl⟩)

private theorem curingRates_const_of_nimfaAssumption1_singleton {N : ℕ} {δ : Fin N → ℝ}
    {v : EuclideanSpace ℝ (Fin N)} (hv : ∀ i, 0 < v i)
    (h1 : NimfaAssumption1 δ (Submodule.span ℝ {v})) :
    ∃ δ₀ : ℝ, δ = fun _ ↦ δ₀ := by
  obtain ⟨δ₀, hδ₀⟩ := Submodule.mem_span_singleton.mp
    ((nimfaAssumption1_iff δ _).mp h1 v (Submodule.mem_span_singleton_self v))
  refine ⟨δ₀, funext fun i ↦ ?_⟩
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hδ₀
  rw [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_curingMatrix_apply] at hi
  exact mul_right_cancel₀ (hv i).ne' hi.symm

private theorem invariantZeroSubspace_span_eq_bot_of_endemic {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hδ : ∀ i, 0 < δ i) (hB : B.IsIrreducible)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    invariantZeroSubspace B (Submodule.span ℝ {endemicEquilibrium δ B}) = ⊥ := by
  have hNpos : 0 < N := pos_of_one_lt_nimfaBasicReproductionNumber hR0
  rw [Submodule.eq_bot_iff]; intro z hz
  obtain ⟨hzV, hBz⟩ := (mem_invariantZeroSubspace_iff B _ z).mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzV
  by_cases ha : a = 0
  · rw [ha, zero_smul]
  · exfalso
    have hBv : B.toEuclideanLin (endemicEquilibrium δ B) = 0 := by
      rw [map_smul] at hBz; exact (smul_eq_zero.mp hBz).resolve_left ha
    have hi0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hNpos⟩)
      (nimfaField_endemicEquilibrium hδ hB hR0)
    have hB0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hNpos⟩) hBv
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      PiLp.zero_apply] at hB0
    simp only [nimfaField_apply, PiLp.zero_apply] at hi0
    have hB0' : ∑ j : Fin N, B ⟨0, hNpos⟩ j * endemicEquilibrium δ B j = 0 := hB0
    rw [hB0', mul_zero, add_zero] at hi0
    linarith [mul_pos (hδ ⟨0, hNpos⟩) (endemicEquilibrium_mem_Ioo hδ hB hR0 ⟨0, hNpos⟩).1]

/-- **Corollary 2, Part A** (`\label{corollary:one_dimensional_solution}`, `main.tex:488-493`,
`1713-1725`): Under `NimfaAssumption1`–`NimfaAssumption4` and $R_0 > 1$, a $1$-dimensional
subspace $\mathcal{V} = \mathrm{span}\{y_1\}$ with $\|y_1\|_2 = 1$ is NIMFA-invariant iff
$\mathcal{V}_0 = \{0\}$, $y_1 = \pm v_\infty / \|v_\infty\|_2$, and $B$ is regular. -/
theorem corollary2_iff_invariant_one_dim {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {y₁ : EuclideanSpace ℝ (Fin N)} (hy₁ : ‖y₁‖ = 1)
    (h1 : NimfaAssumption1 δ (Submodule.span ℝ {y₁}))
    (h2 : NimfaAssumption2 (Submodule.span ℝ {y₁}))
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B) :
    let V := Submodule.span ℝ {y₁}
    let v_inf := endemicEquilibrium δ B
    IsNimfaInvariantSubspace δ B V ↔
      invariantZeroSubspace B V = ⊥ ∧
        (y₁ = ‖v_inf‖⁻¹ • v_inf ∨ y₁ = -(‖v_inf‖⁻¹ • v_inf)) ∧
        IsRegularMatrix B := by
  intro V v_inf
  have hNpos : 0 < N := pos_of_one_lt_nimfaBasicReproductionNumber hR0
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  obtain ⟨hδ_pos, _⟩ := (nimfaAssumption3_iff δ B).mp h3
  obtain ⟨_, hB_irr⟩ := (nimfaAssumption4_iff B).mp h4
  have hv_inf_oo : ∀ i, v_inf i ∈ Ioo (0 : ℝ) 1 := endemicEquilibrium_mem_Ioo hδ_pos hB_irr hR0
  have hv_inf_ne : v_inf ≠ 0 := endemicEquilibrium_ne_zero hδ_pos hB_irr hR0
  have hv_inf_norm_pos : 0 < ‖v_inf‖ := norm_pos_iff.mpr hv_inf_ne
  constructor
  · intro hinv
    have hv_inf_V : v_inf ∈ V :=
      mem_span_endemicEquilibrium_of_isNimfaInvariantSubspace h2 h3 h4 hR0 hinv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_inf_V
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_smul] at hc; exact hv_inf_ne hc.symm
    have habs_c : |c| = ‖v_inf‖ := by
      have h := congrArg norm hc; rwa [norm_smul, Real.norm_eq_abs, hy₁, mul_one] at h
    have hy₁_eq : y₁ = ‖v_inf‖⁻¹ • v_inf ∨ y₁ = -(‖v_inf‖⁻¹ • v_inf) := by
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · right; have hceq : c = -‖v_inf‖ := by linarith [abs_of_neg hc_neg]
        nth_rw 2 [← hc]; rw [hceq, neg_smul, smul_neg, smul_smul,
          inv_mul_cancel₀ hv_inf_norm_pos.ne', one_smul, neg_neg]
      · left; have hceq : c = ‖v_inf‖ := by linarith [abs_of_pos hc_pos]
        nth_rw 2 [← hc]; rw [hceq, smul_smul, inv_mul_cancel₀ hv_inf_norm_pos.ne', one_smul]
    have hV_eq_vinf : V = Submodule.span ℝ {v_inf} := by
      change Submodule.span ℝ {y₁} = Submodule.span ℝ {v_inf}
      rw [← hc]; exact (span_singleton_smul_eq hc_ne y₁).symm
    have hBvinf_V : B.toEuclideanLin v_inf ∈ V :=
      toEuclideanLin_mem_of_isNimfaInvariantSubspace h1 hinv hv_inf_V
    rw [hV_eq_vinf] at hBvinf_V
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hBvinf_V
    have hlam_pos : 0 < lam := by
      have hi0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hNpos⟩)
        (nimfaField_endemicEquilibrium hδ_pos hB_irr hR0)
      have hB0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hNpos⟩) hlam
      simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
        PiLp.smul_apply, smul_eq_mul] at hB0
      have hB0' :
          ∑ j : Fin N, B ⟨0, hNpos⟩ j * endemicEquilibrium δ B j = lam * v_inf ⟨0, hNpos⟩ :=
        hB0.symm
      rw [nimfaField_apply, PiLp.zero_apply, hB0'] at hi0
      have h1_pos := mul_pos (hδ_pos ⟨0, hNpos⟩) (hv_inf_oo ⟨0, hNpos⟩).1
      have h2_pos := mul_pos (sub_pos.mpr (hv_inf_oo ⟨0, hNpos⟩).2) (hv_inf_oo ⟨0, hNpos⟩).1
      nlinarith
    have hdiag_V : diagVecMul v_inf (B.toEuclideanLin v_inf) ∈ V := by
      rw [← Submodule.orthogonal_orthogonal V]
      refine (Submodule.mem_orthogonal' Vᗮ _).mpr fun w hw ↦ ?_
      rw [real_inner_comm]; exact inner_diagVecMul_toEuclideanLin_eq_zero h1 hinv hv_inf_V hw
    rw [hV_eq_vinf] at hdiag_V
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hdiag_V
    have hv_const : ∀ i : Fin N, v_inf i = μ / lam := fun i ↦ by
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hμ
      have hBi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hlam
      rw [PiLp.smul_apply, smul_eq_mul] at hBi
      rw [PiLp.smul_apply, smul_eq_mul, diagVecMul_apply, ← hBi] at hi
      exact eq_div_of_mul_eq hlam_pos.ne'
        (by linarith [mul_right_cancel₀ (hv_inf_oo i).1.ne' (by linarith :
          lam * v_inf i * v_inf i = μ * v_inf i)])
    have hreg : IsRegularMatrix B := by
      rw [isRegularMatrix_iff]
      have hrow (i : Fin N) : ∑ k : Fin N, B i k = lam := by
        have hBi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hlam
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, PiLp.toLp_apply,
          Matrix.mulVec, dotProduct] at hBi
        have hsum : ∑ k : Fin N, B i k * v_inf k = (∑ k : Fin N, B i k) * (μ / lam) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hv_const k]
        have hBi' : ∑ k : Fin N, B i k * v_inf k = lam * v_inf i := hBi.symm
        rw [hsum, hv_const i] at hBi'
        exact mul_right_cancel₀ (hv_const i ▸ (hv_inf_oo i).1).ne' (by linarith)
      exact fun i j ↦ (hrow i).trans (hrow j).symm
    exact ⟨hV_eq_vinf ▸ invariantZeroSubspace_span_eq_bot_of_endemic hδ_pos hB_irr hR0,
      hy₁_eq, hreg⟩
  · rintro ⟨-, hy₁_eq, hreg⟩
    have hV_eq_vinf : V = Submodule.span ℝ {v_inf} := by
      change Submodule.span ℝ {y₁} = Submodule.span ℝ {v_inf}
      rcases hy₁_eq with rfl | rfl
      · exact span_singleton_smul_eq (inv_ne_zero hv_inf_norm_pos.ne') v_inf
      · rw [← neg_smul]
        exact span_singleton_smul_eq (neg_ne_zero.mpr (inv_ne_zero hv_inf_norm_pos.ne')) v_inf
    obtain ⟨δ₀, hδ_const⟩ := curingRates_const_of_nimfaAssumption1_singleton
      (fun i ↦ (hv_inf_oo i).1) (by rw [← hV_eq_vinf]; exact h1)
    have hδ₀_pos : 0 < δ₀ := by have h := hδ_pos ⟨0, hNpos⟩; rwa [hδ_const] at h
    let d : ℝ := ∑ k : Fin N, B ⟨0, hNpos⟩ k
    have hrow (i : Fin N) : ∑ k : Fin N, B i k = d := (isRegularMatrix_iff B).mp hreg i ⟨0, hNpos⟩
    obtain ⟨_, hδ_lt_d, hv_inf_formula⟩ :=
      endemicEquilibrium_of_isRegularMatrix hδ₀_pos hB_irr hrow (hδ_const ▸ hR0)
    have hcoeff_ne : 1 - δ₀ / d ≠ 0 :=
      sub_ne_zero.mpr ((div_lt_one (hδ₀_pos.trans hδ_lt_d)).mpr hδ_lt_d).ne'
    have hV_eq_ones : V = Submodule.span ℝ {allOnesVec N} := by
      rw [hV_eq_vinf]; dsimp only [v_inf]; rw [hδ_const, hv_inf_formula]
      exact span_singleton_smul_eq hcoeff_ne (allOnesVec N)
    rw [isNimfaInvariantSubspace_iff, hV_eq_ones]
    intro v hv; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨-δ₀ * a + (1 - a) * (d * a), ?_⟩
    ext i
    rw [nimfaField_apply, hδ_const, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
    simp only [PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one, ← Finset.sum_mul, hrow i]

/-- **Corollary 2, Part B** (`\label{corollary:one_dimensional_solution}`, sharp
homogeneous-curing version): Under `NimfaAssumption3 δ B`, `NimfaAssumption4 B`, $R_0 > 1$, and
homogeneous curing rates $\delta_i = \delta_0$, $\mathrm{span}\{v_\infty\}$ is NIMFA-invariant,
equivalently $v_{\mathrm{apx}}(t) = c(t) v_\infty$ is exact for all
$v_0 \in [0, 1]^N \cap \mathrm{span}\{v_\infty\}$, iff $B$ is regular. -/
theorem corollary2_v_apx_exact_iff {N : ℕ} {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (h3 : NimfaAssumption3 δ B) (h4 : NimfaAssumption4 B)
    (hR0 : 1 < nimfaBasicReproductionNumber δ B)
    (hδ_hom : ∃ δ₀ : ℝ, δ = fun _ ↦ δ₀) :
    let v_inf := endemicEquilibrium δ B
    let V := Submodule.span ℝ {v_inf}
    (IsNimfaInvariantSubspace δ B V ↔ IsRegularMatrix B) ∧
    ((∀ v₀ : EuclideanSpace ℝ (Fin N), (∀ i, v₀ i ∈ Icc (0 : ℝ) 1) → v₀ ∈ V →
        ∀ v : ℝ → EuclideanSpace ℝ (Fin N), v 0 = v₀ → IsNimfaSolutionOn δ B v (Ici 0) →
          ∀ t ∈ Ici (0 : ℝ), v t ∈ V) ↔ IsRegularMatrix B) := by
  intro v_inf V
  obtain ⟨hδ_pos, hB_nn⟩ := (nimfaAssumption3_iff δ B).mp h3
  obtain ⟨_, hB_irr⟩ := (nimfaAssumption4_iff B).mp h4
  obtain ⟨δ₀, hδ_const⟩ := hδ_hom
  have hv_inf_oo : ∀ i, v_inf i ∈ Ioo (0 : ℝ) 1 := endemicEquilibrium_mem_Ioo hδ_pos hB_irr hR0
  have hv_inf_norm_pos : 0 < ‖v_inf‖ :=
    norm_pos_iff.mpr (endemicEquilibrium_ne_zero hδ_pos hB_irr hR0)
  let y₁ : EuclideanSpace ℝ (Fin N) := ‖v_inf‖⁻¹ • v_inf
  have hy₁_norm : ‖y₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_inf_norm_pos),
      inv_mul_cancel₀ hv_inf_norm_pos.ne']
  have hV_eq : Submodule.span ℝ {y₁} = V :=
    span_singleton_smul_eq (inv_ne_zero hv_inf_norm_pos.ne') v_inf
  have hpartA := corollary2_iff_invariant_one_dim hy₁_norm
    (by rw [hδ_const]; exact nimfaAssumption1_of_const δ₀ _)
    (by rw [nimfaAssumption2_iff, hV_eq]
        exact ⟨v_inf, Submodule.mem_span_singleton_self _, fun i ↦ (hv_inf_oo i).1⟩)
    h3 h4 hR0
  dsimp only at hpartA
  have hiff1 : IsNimfaInvariantSubspace δ B V ↔ IsRegularMatrix B := by
    rw [← hV_eq]
    exact ⟨fun h ↦ (hpartA.mp h).2.2, fun hreg ↦ hpartA.mpr
      ⟨hV_eq ▸ invariantZeroSubspace_span_eq_bot_of_endemic hδ_pos hB_irr hR0, Or.inl rfl, hreg⟩⟩
  refine ⟨hiff1, ⟨fun htraj ↦ ?_, fun hreg v₀ _ hv₀_V v hv0 hv_sol t ht ↦ ?_⟩⟩
  · rw [← hiff1]
    have hV_inv_deriv (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : nimfaField δ B (c • v_inf) ∈ V := by
      have hv0_Icc : ∀ i, (c • v_inf) i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc]
        exact ⟨mul_nonneg hc0 (hv_inf_oo i).1.le, by nlinarith [(hv_inf_oo i).1, (hv_inf_oo i).2]⟩
      obtain ⟨v, hv0, hv_sol, _⟩ :=
        exists_nimfa_trajectory_Ici (fun i ↦ (hδ_pos i).le) hB_nn 0 hv0_Icc
      simpa [hv0] using nimfaField_mem_of_trajectory_mem_Ici hv_sol
        (htraj (c • v_inf) hv0_Icc (V.smul_mem c (Submodule.mem_span_singleton_self _))
          v hv0 hv_sol)
    have hf1 := hV_inv_deriv 1 zero_le_one le_rfl
    have hfhalf := hV_inv_deriv (1 / 2) (by norm_num) (by norm_num)
    have hlin_quad (a : ℝ) : nimfaField δ B (a • v_inf) =
        a • (B.toEuclideanLin v_inf - (curingMatrix δ).toEuclideanLin v_inf) -
          (a ^ 2) • diagVecMul v_inf (B.toEuclideanLin v_inf) := by
      rw [nimfaField_eq_sub_diagVecMul, map_smul, map_smul, smul_diagVecMul, diagVecMul_smul,
        smul_smul, smul_sub, sq]
    rw [hlin_quad 1, one_smul, one_pow, one_smul] at hf1
    rw [hlin_quad (1 / 2)] at hfhalf
    have hquad_V : diagVecMul v_inf (B.toEuclideanLin v_inf) ∈ V := by
      have hcomb := V.sub_mem (V.smul_mem 4 hfhalf) (V.smul_mem 2 hf1)
      have hsimp : (4 : ℝ) • ((1 / 2 : ℝ) •
            (B.toEuclideanLin v_inf - (curingMatrix δ).toEuclideanLin v_inf) -
            (1 / 2 : ℝ) ^ 2 • diagVecMul v_inf (B.toEuclideanLin v_inf)) -
          (2 : ℝ) • ((B.toEuclideanLin v_inf - (curingMatrix δ).toEuclideanLin v_inf) -
            diagVecMul v_inf (B.toEuclideanLin v_inf)) =
          diagVecMul v_inf (B.toEuclideanLin v_inf) := by module
      rwa [hsimp] at hcomb
    have hlin_V : B.toEuclideanLin v_inf - (curingMatrix δ).toEuclideanLin v_inf ∈ V := by
      simpa using V.add_mem hf1 hquad_V
    rw [isNimfaInvariantSubspace_iff]
    intro x hx; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [hlin_quad a]
    exact V.sub_mem (V.smul_mem a hlin_V) (V.smul_mem (a ^ 2) hquad_V)
  · exact mem_of_isNimfaInvariantSubspace (hiff1.mpr hreg) ht
      (hv_sol.continuousOn.mono Icc_subset_Ici_self) (hv0 ▸ hv₀_V)
      (fun _ hs ↦ hv_sol.hasDerivAt_Ioi hs.1) t ⟨ht, le_rfl⟩

/-- **Errata counterexamples for the "Furthermore" clause of Corollary 2** (`main.tex:489-490`):
1. For regular $2$-node $B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and heterogeneous
   $\delta = (1/4, 1/2)$, $v_\infty = (7/10, 7/12)^T$, yet the trajectory from
   $\frac{1}{2} v_\infty \in [0, 1]^2 \cap \mathrm{span}\{v_\infty\}$ leaves
   $\mathrm{span}\{v_\infty\}$.
2. For non-regular `pathGraph3Adj` with $\delta \equiv 1$, $v(t) = v_\infty$ stays in
   $\mathrm{span}\{v_\infty\}$ for all $t \ge 0$. -/
theorem corollary2_erratum_counterexamples :
    (let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
     let δ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
     NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
       1 < nimfaBasicReproductionNumber δ B ∧ IsRegularMatrix B ∧
       endemicEquilibrium δ B = WithLp.toLp 2 ![7 / 10, 7 / 12] ∧
       (∀ i, ((1 / 2 : ℝ) • endemicEquilibrium δ B) i ∈ Icc (0 : ℝ) 1) ∧
       nimfaField δ B ((1 / 2 : ℝ) • endemicEquilibrium δ B) ∉
         Submodule.span ℝ {endemicEquilibrium δ B} ∧
       ∃ v : ℝ → EuclideanSpace ℝ (Fin 2),
         v 0 = (1 / 2 : ℝ) • endemicEquilibrium δ B ∧
         IsNimfaSolutionOn δ B v (Ici 0) ∧
         ∃ t ∈ Ici (0 : ℝ), v t ∉ Submodule.span ℝ {endemicEquilibrium δ B}) ∧
    (let B := pathGraph3Adj
     let δ : Fin 3 → ℝ := fun _ ↦ 1
     NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
       1 < nimfaBasicReproductionNumber δ B ∧ ¬ IsRegularMatrix B ∧
       let v_inf := endemicEquilibrium δ B
       (∀ i, v_inf i ∈ Icc (0 : ℝ) 1) ∧
       IsNimfaSolutionOn δ B (fun _ ↦ v_inf) (Ici 0) ∧
       ∀ t ∈ Ici (0 : ℝ), (fun _ : ℝ ↦ v_inf) t ∈ Submodule.span ℝ {v_inf}) := by
  constructor
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let δ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    have hδ_pos : ∀ i : Fin 2, 0 < δ i := fun i ↦ by fin_cases i <;> norm_num [δ]
    have hB_nn : ∀ i j : Fin 2, 0 ≤ B i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [B]
    have hB_irr : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos hB_nn]; intro i j
      fin_cases i <;> fin_cases j <;> first
        | (refine ⟨1, Nat.one_pos, ?_⟩; simp [B]; done)
        | (refine ⟨2, by decide, ?_⟩; simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two])
    have hMeig : ((curingMatrix δ)⁻¹ * B) *ᵥ ![Real.sqrt 2, 1] =
        (2 * Real.sqrt 2) • ![Real.sqrt 2, 1] := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      ext i; fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          inv_curingMatrix_mul_apply (fun k ↦ (hδ_pos k).ne'), B, δ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one]
      · norm_num; linarith
      · linarith
    have hR0_eq : nimfaBasicReproductionNumber δ B = 2 * Real.sqrt 2 := by
      rw [nimfaBasicReproductionNumber_def, ← Matrix.perronRoot_def]
      exact Matrix.perronRoot_eq_of_isIrreducible_mulVec
        (isIrreducible_inv_curingMatrix_mul hδ_pos hB_irr) (by positivity)
        (fun i ↦ by fin_cases i <;> simp) hMeig
    have hR0 : 1 < nimfaBasicReproductionNumber δ B := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
      linarith
    let v_cand : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 10, 7 / 12]
    have hv_inf_eq : endemicEquilibrium δ B = v_cand :=
      (endemicEquilibrium_eq_of_isEquilibrium hδ_pos hB_irr hR0
        (fun i ↦ by fin_cases i <;> norm_num [v_cand])
        (fun h0 ↦ by
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
          norm_num [v_cand] at h)
        (by ext i; fin_cases i <;> simp [nimfaField_apply, Fin.sum_univ_two, B, δ, v_cand] <;>
          norm_num)).symm
    have hhalf_mem : ∀ i : Fin 2, ((1 / 2 : ℝ) • endemicEquilibrium δ B) i ∈ Icc (0 : ℝ) 1 := by
      rw [hv_inf_eq]; intro i; fin_cases i <;> norm_num [v_cand]
    have hf_not_mem : nimfaField δ B ((1 / 2 : ℝ) • endemicEquilibrium δ B) ∉
        Submodule.span ℝ {endemicEquilibrium δ B} := by
      rw [hv_inf_eq, Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul, nimfaField_apply, Fin.sum_univ_two, Fin.isValue,
        B, δ, v_cand, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linarith
    obtain ⟨v, hv0, hv_sol, _⟩ :=
      exists_nimfa_trajectory_Ici (fun i ↦ (hδ_pos i).le) hB_nn 0 hhalf_mem
    refine ⟨(nimfaAssumption3_iff δ B).mpr ⟨hδ_pos, hB_nn⟩,
      (nimfaAssumption4_iff B).mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, hB_irr⟩,
      hR0, (isRegularMatrix_iff B).mpr (fun i j ↦ by fin_cases i <;> fin_cases j <;>
        simp [B, Fin.sum_univ_two]), hv_inf_eq, hhalf_mem, hf_not_mem, v, hv0, hv_sol, ?_⟩
    by_contra hall; push Not at hall
    exact hf_not_mem (hv0 ▸ nimfaField_mem_of_trajectory_mem_Ici hv_sol hall)
  · let B := pathGraph3Adj
    let δ : Fin 3 → ℝ := fun _ ↦ 1
    have hδ_pos : ∀ i : Fin 3, 0 < δ i := fun _ ↦ zero_lt_one
    have hB_nn : ∀ i j : Fin 3, 0 ≤ B i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [B, pathGraph3Adj_def]
    have hB_irr : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos hB_nn]; intro i j
      fin_cases i <;> fin_cases j <;> first
        | (refine ⟨1, Nat.one_pos, ?_⟩; simp [B, pathGraph3Adj_def]; done)
        | (refine ⟨2, by decide, ?_⟩;
            simp [B, pathGraph3Adj_def, sq, Matrix.mul_apply, Fin.sum_univ_three])
    have hMeig : ((curingMatrix δ)⁻¹ * B) *ᵥ ![1, Real.sqrt 2, 1] =
        (Real.sqrt 2) • ![1, Real.sqrt 2, 1] := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      ext i; fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
          inv_curingMatrix_mul_apply (fun k ↦ (hδ_pos k).ne'), B, δ, pathGraph3Adj_def,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · ring
      · linarith
      · ring
    have hR0_eq : nimfaBasicReproductionNumber δ B = Real.sqrt 2 := by
      rw [nimfaBasicReproductionNumber_def, ← Matrix.perronRoot_def]
      exact Matrix.perronRoot_eq_of_isIrreducible_mulVec
        (isIrreducible_inv_curingMatrix_mul hδ_pos hB_irr) (Real.sqrt_nonneg 2)
        (fun i ↦ by fin_cases i <;> simp) hMeig
    have hR0 : 1 < nimfaBasicReproductionNumber δ B := by
      rw [hR0_eq, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hnot_reg : ¬ IsRegularMatrix B := fun hreg ↦ by
      have h01 := (isRegularMatrix_iff B).mp hreg 0 1
      simp [B, pathGraph3Adj_def, Fin.sum_univ_three] at h01
    let v_inf := endemicEquilibrium δ B
    exact ⟨(nimfaAssumption3_iff δ B).mpr ⟨hδ_pos, hB_nn⟩,
      (nimfaAssumption4_iff B).mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, pathGraph3Adj_def], hB_irr⟩, hR0, hnot_reg,
      fun i ↦ ⟨(endemicEquilibrium_mem_Ioo hδ_pos hB_irr hR0 i).1.le,
        (endemicEquilibrium_mem_Ioo hδ_pos hB_irr hR0 i).2.le⟩,
      by rw [isNimfaSolutionOn_iff]; intro t _
         rw [nimfaField_endemicEquilibrium hδ_pos hB_irr hR0]
         exact hasDerivWithinAt_const t (Ici 0) v_inf,
      fun _ _ ↦ Submodule.mem_span_singleton_self v_inf⟩

/-- **Counterexample to Section 3 claim (`main.tex:303`)**: $R_0 > 1$ and irreducible $B$ do
not alone force $v_\infty \in \mathcal{V}$ or `NimfaAssumption2 V` for a NIMFA-invariant
subspace $\mathcal{V}$. On `pathGraph3Adj` with $\delta \equiv 1/2$,
$R_0 = 2\sqrt{2} > 1$, yet the $1$-dimensional subspace
$\mathcal{V} = \mathrm{span}\{(1, 0, -1)^T\} \subseteq \ker B$ satisfies `NimfaAssumption1`,
`NimfaAssumption3`, `NimfaAssumption4`, and `IsNimfaInvariantSubspace`, while every
$v \in \mathcal{V}$ has $v_1 = 0$, so `¬ NimfaAssumption2 V` and `endemicEquilibrium δ B ∉ V`. -/
theorem assumption2_not_implied_by_R0_gt_one :
    let B := pathGraph3Adj
    let δ : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0, -1]}
    Module.finrank ℝ V = 1 ∧
      NimfaAssumption1 δ V ∧ NimfaAssumption3 δ B ∧ NimfaAssumption4 B ∧
      1 < nimfaBasicReproductionNumber δ B ∧
      IsNimfaInvariantSubspace δ B V ∧
      ¬ NimfaAssumption2 V ∧
      endemicEquilibrium δ B ∉ V := by
  intro B δ V
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, -1]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
    simp [u₀] at h
  have hfin : Module.finrank ℝ V = 1 := finrank_span_singleton hu₀_ne
  have h1 : NimfaAssumption1 δ V := nimfaAssumption1_of_const (1 / 2 : ℝ) V
  have hδ_pos : ∀ i : Fin 3, 0 < δ i := fun _ ↦ by norm_num [δ]
  have hB_nn : ∀ i j : Fin 3, 0 ≤ B i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [B, pathGraph3Adj_def]
  have h3 : NimfaAssumption3 δ B := (nimfaAssumption3_iff δ B).mpr ⟨hδ_pos, hB_nn⟩
  have hB_irr : B.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hB_nn]
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | (refine ⟨1, Nat.one_pos, ?_⟩; simp [B, pathGraph3Adj_def]; done)
      | (refine ⟨2, by decide, ?_⟩;
          simp [B, pathGraph3Adj_def, sq, Matrix.mul_apply, Fin.sum_univ_three])
  have h4 : NimfaAssumption4 B :=
    (nimfaAssumption4_iff B).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B, pathGraph3Adj_def], hB_irr⟩
  have hMeig : ((curingMatrix δ)⁻¹ * B) *ᵥ ![1, Real.sqrt 2, 1] =
      (2 * Real.sqrt 2) • ![1, Real.sqrt 2, 1] := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        inv_curingMatrix_mul_apply (fun k ↦ (hδ_pos k).ne'), B, δ, pathGraph3Adj_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · norm_num
    · norm_num; linarith
    · norm_num
  have hR0_eq : nimfaBasicReproductionNumber δ B = 2 * Real.sqrt 2 := by
    rw [nimfaBasicReproductionNumber_def, ← Matrix.perronRoot_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec
      (isIrreducible_inv_curingMatrix_mul hδ_pos hB_irr) (by positivity)
      (fun i ↦ by fin_cases i <;> simp) hMeig
  have hR0 : 1 < nimfaBasicReproductionNumber δ B := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hinv : IsNimfaInvariantSubspace δ B V := by
    rw [isNimfaInvariantSubspace_iff]
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨-(1 / 2 : ℝ) * c, ?_⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, nimfaField_apply,
        Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, B, δ, pathGraph3Adj_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  have hcoord1 : ∀ v ∈ V, v 1 = 0 := by
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp
  have hnot2 : ¬ NimfaAssumption2 V := by
    rw [nimfaAssumption2_iff]
    rintro ⟨v, hv, hpos⟩
    linarith [hcoord1 v hv, hpos 1]
  have hnot_vinf : endemicEquilibrium δ B ∉ V := fun hmem ↦ by
    have hpos := (endemicEquilibrium_mem_Ioo hδ_pos hB_irr hR0 1).1
    linarith [hcoord1 _ hmem]
  exact ⟨hfin, h1, h3, h4, hR0, hinv, hnot2, hnot_vinf⟩

end Papers.arxiv_2102_13151
