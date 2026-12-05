module

/- Source paper attribution (adapted work):
   Adapted from Nestor Jara, "Smoothness of class C^2 of nonautonomous linearization without
   spectral conditions", Journal of Dynamics and Differential Equations (2022),
   DOI: 10.1007/s10884-022-10207-5, arXiv:2107.06745 (v1), https://arxiv.org/abs/2107.06745.
   Copyright (c) 2021 Nestor Jara, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties). This file is an AI-generated Lean 4
   formalization adapted from the source work; no endorsement by the original author is implied. -/

public import Papers.arxiv_2107_06745.QuasilinearIntegral

import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Topological Equivalence of Nonautonomous Linear and Quasilinear Systems

This module formalizes Definition 3.1 (`\label{208}`) and Theorem 3.2 (`\label{167}`) of
`arXiv:2107.06745v1`: the definition of topological equivalence on an interval `J`, its inverse
characterization, the auxiliary fixed-point maps `w*` and `z*`, the conjugacies `H` and `G`,
intertwining and mutual inverse laws, homeomorphism proofs, and the global topological equivalence
theorem on `[0, ∞)` under `(c1)`–`(c3)`.

## Main declarations

- `Papers.«arxiv-2107.06745».IsTopologicallyEquivalentWith`,
  `Papers.«arxiv-2107.06745».IsTopologicallyEquivalentOn`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentWith_inverse_bddAbove_and_isHomeomorph`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentWith_inverse_maps_sol`:
  topological equivalence on an interval `J` and its inverse characterization.
- `Papers.«arxiv-2107.06745».auxW`, `Papers.«arxiv-2107.06745».auxZ`,
  `Papers.«arxiv-2107.06745».forwardConj`, `Papers.«arxiv-2107.06745».backwardConj`,
  `Papers.«arxiv-2107.06745».backwardConj_eq_transitionOp_zero`,
  `Papers.«arxiv-2107.06745».forwardConj_linearSol`,
  `Papers.«arxiv-2107.06745».backwardConj_quasilinearSol`,
  `Papers.«arxiv-2107.06745».forwardConj_backwardConj`,
  `Papers.«arxiv-2107.06745».backwardConj_forwardConj`,
  `Papers.«arxiv-2107.06745».forwardConjHomeomorph`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentWith_forwardConj`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentOn_Ici_zero`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentOn_Ici_zero_of_bounded`:
  auxiliary maps, conjugacies, intertwining identities, mutual inverses, homeomorphism proofs,
  and the topological equivalence theorem under `(c1)`–`(c3)`.

## Source correspondence

Corresponds to Section 3 ("Topological equivalence", lines 155–371) of
`main.tex` (`arXiv:2107.06745v1`):
- `\label{208}`: `Papers.«arxiv-2107.06745».IsTopologicallyEquivalentWith`,
  `Papers.«arxiv-2107.06745».IsTopologicallyEquivalentOn`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentWith_inverse_bddAbove_and_isHomeomorph`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentWith_inverse_maps_sol`.
- `\label{166}`: `Papers.«arxiv-2107.06745».auxW`, `Papers.«arxiv-2107.06745».auxZ`
  (note: in `main.tex`, `w*` and `z*` have swapped role labels compared to Steps 1–2; here `auxW`
  denotes the fixed point solving `w*(t; (τ, ξ)) = ∫₀^∞ G(t, s) f(s, X(s, τ) ξ + w*(s; (τ, ξ))) ds`
  and `auxZ` denotes `-∫₀^∞ G(t, s) f(s, y(s, τ, η)) ds`).
- `\label{164}`, `\label{165}`: `Papers.«arxiv-2107.06745».auxZ_comp_quasilinearSol`.
- `\label{160}`, `\label{161}`: `Papers.«arxiv-2107.06745».forwardConj`,
  `Papers.«arxiv-2107.06745».backwardConj`.
- `\label{169}`: `Papers.«arxiv-2107.06745».backwardConj_eq_transitionOp_zero`.
- `\label{162}`, `\label{163}`: `Papers.«arxiv-2107.06745».forwardConj_linearSol`,
  `Papers.«arxiv-2107.06745».backwardConj_quasilinearSol`.
- `\label{167}`: `Papers.«arxiv-2107.06745».isTopologicallyEquivalentWith_forwardConj`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentOn_Ici_zero`,
  `Papers.«arxiv-2107.06745».isTopologicallyEquivalentOn_Ici_zero_of_bounded`.

## Formalization Notes

- In `main.tex` line 233 and lines 335–369, `H(t, ξ) = ξ + z*(t; (t, ξ))` and
  `G(t, η) = η + w*(t; (t, η))` are both written with `+ w*` in line 233 and swapped `w*`/`z*`
  names in Steps 5–6; our definitions `forwardConj` (`ξ + auxW`) and `backwardConj` (`η + auxZ`)
  disambiguate these cleanly.
- `isTopologicallyEquivalentOn_Ici_zero_of_bounded` does not require an explicit `(c1)` dichotomy
  bound because the proof of Theorem 3.2 only uses `(c1)` via the invariant complementary
  projectors and the Green-integral bounds `(c2)`–`(c3)`, while local integrability of `v` follows
  from `IsUniformlyBoundedNonsingular` and `(c3)`.
-/

@[expose] public section

open BoundedContinuousFunction Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. Topological Equivalence on an Interval `J` -/

section TopologicalEquivalenceDef

/-- Systems `x' = A(t) x` and `y' = A(t) y + f(t, y)` are `J`-topologically equivalent via
`H : J × ℝ^d → ℝ^d` (`\label{208}`): `H` sends every solution of `x' = A(t) x` on `J` to a
solution of `y' = A(t) y + f(t, y)` on `J`, `H(t, u) - u` is uniformly bounded on `J × ℝ^d`, and
`u ↦ H(τ, u)` is a homeomorphism of `ℝ^d` for every `τ ∈ J`. -/
def IsTopologicallyEquivalentWith {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x, IsLinearSolOn A J x → IsQuasilinearSolOn A f J (fun t ↦ H t (x t))) ∧
    BddAbove ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖H p.1 p.2 - p.2‖) '' (J ×ˢ univ)) ∧
    (∀ τ ∈ J, IsHomeomorph (H τ))

lemma isTopologicallyEquivalentWith_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsTopologicallyEquivalentWith A f J H =
      ((∀ x, IsLinearSolOn A J x → IsQuasilinearSolOn A f J (fun t ↦ H t (x t))) ∧
        BddAbove ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖H p.1 p.2 - p.2‖) '' (J ×ˢ univ)) ∧
        (∀ τ ∈ J, IsHomeomorph (H τ))) := rfl

@[simp, grind =]
lemma isTopologicallyEquivalentWith_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : Set ℝ} {H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsTopologicallyEquivalentWith A f J H ↔
      (∀ x, IsLinearSolOn A J x → IsQuasilinearSolOn A f J (fun t ↦ H t (x t))) ∧
        BddAbove ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖H p.1 p.2 - p.2‖) '' (J ×ˢ univ)) ∧
        (∀ τ ∈ J, IsHomeomorph (H τ)) := Iff.rfl

/-- Systems `x' = A(t) x` and `y' = A(t) y + f(t, y)` are `J`-topologically equivalent when there
exists a conjugacy `H` satisfying `IsTopologicallyEquivalentWith A f J H`. -/
def IsTopologicallyEquivalentOn {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) : Prop :=
  ∃ H, IsTopologicallyEquivalentWith A f J H

lemma isTopologicallyEquivalentOn_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) :
    IsTopologicallyEquivalentOn A f J = ∃ H, IsTopologicallyEquivalentWith A f J H := rfl

@[simp, grind =]
lemma isTopologicallyEquivalentOn_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : Set ℝ} :
    IsTopologicallyEquivalentOn A f J ↔ ∃ H, IsTopologicallyEquivalentWith A f J H := Iff.rfl

/-- Inverse characterization clause of `J`-topological equivalence: if `G(τ, ·)` is the pointwise
inverse of `H(τ, ·)` for every `τ ∈ J`, then `G(t, u) - u` is bounded on `J × ℝ^d` and each
`G(τ, ·)` is a homeomorphism of `ℝ^d`. -/
theorem isTopologicallyEquivalentWith_inverse_bddAbove_and_isHomeomorph {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : Set ℝ}
    {H G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH : IsTopologicallyEquivalentWith A f J H)
    (hinv : ∀ τ ∈ J, LeftInverse (G τ) (H τ) ∧ RightInverse (G τ) (H τ)) :
    BddAbove ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖G p.1 p.2 - p.2‖) '' (J ×ˢ univ)) ∧
      (∀ τ ∈ J, IsHomeomorph (G τ)) := by
  obtain ⟨_, ⟨C, hC⟩, hhomeo⟩ := hH
  refine ⟨⟨C, ?_⟩, fun τ hτ ↦ ?_⟩
  · rintro _ ⟨⟨t, u⟩, ⟨ht, _⟩, rfl⟩
    have hH_mem : ‖H t (G t u) - G t u‖ ≤ C :=
      hC ⟨(t, G t u), ⟨ht, mem_univ _⟩, rfl⟩
    rw [(hinv t ht).2 u] at hH_mem
    simpa only [norm_sub_rev] using hH_mem
  · let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      (hhomeo τ hτ).homeomorph (H τ)
    have hG_eq : G τ = e.symm := by
      ext u i
      have hu : G τ u = e.symm u := by
        calc G τ u = G τ (e (e.symm u)) := by simp
          _ = G τ (H τ (e.symm u)) := rfl
          _ = e.symm u := (hinv τ hτ).1 (e.symm u)
      rw [hu]
    rw [hG_eq]
    exact e.symm.isHomeomorph

/-- On `[0, ∞)`, the pointwise inverse `G(t, ·) = H(t, ·)⁻¹` of a topological equivalence `H`
maps every solution of the quasilinear system `y' = A(t) y + f(t, y)` to a solution of the linear
system `x' = A(t) x`. -/
theorem isTopologicallyEquivalentWith_inverse_maps_sol {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {H G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH : IsTopologicallyEquivalentWith A f (Ici 0) H)
    (hinv : ∀ τ ≥ 0, LeftInverse (G τ) (H τ) ∧ RightInverse (G τ) (H τ))
    {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsQuasilinearSolOn A f (Ici 0) y) :
    IsLinearSolOn A (Ici 0) (fun t ↦ G t (y t)) := by
  let x : ℝ → EuclideanSpace ℝ (Fin d) := linearSol A 0 (G 0 (y 0))
  have hx_sol : IsLinearSolOn A (Ici 0) x := isLinearSolOn_linearSol hA 0 (G 0 (y 0))
  have hHx_sol : IsQuasilinearSolOn A f (Ici 0) (fun t ↦ H t (x t)) := hH.1 x hx_sol
  have hinit : H 0 (x 0) = y 0 := by
    simp only [x, linearSol_init]
    exact (hinv 0 le_rfl).2 (y 0)
  have hEq : ∀ t ≥ 0, H t (x t) = y t := fun t ht ↦ by
    have h1 := eq_quasilinearSol_of_isQuasilinearSolOn_of_integrable hA hf hv_loc hHx_sol le_rfl ht
    have h2 := eq_quasilinearSol_of_isQuasilinearSolOn_of_integrable hA hf hv_loc hy le_rfl ht
    rw [h1, h2, hinit]
  have hG_eq : EqOn (fun t ↦ G t (y t)) x (Ici 0) := fun t ht ↦ by
    dsimp only
    rw [← hEq t ht]
    exact (hinv t ht).1 (x t)
  intro t ht
  have hd := (hx_sol t ht).congr hG_eq (hG_eq ht)
  simpa only [hG_eq ht] using hd

end TopologicalEquivalenceDef

/-! ### 2. Auxiliary Fixed Points `w*`, `z*` and Conjugacy Maps `H`, `G` -/

section FixedPointsAndConjugacies

private noncomputable def greenOpBCF {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  fun t ↦ ∫ s in Ici 0, greenOp A P Q t s (g s)

private lemma continuousOn_greenOpBCF {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG : HasBoundedGreenIntegral A P Q u p)
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s) :
    ContinuousOn (greenOpBCF A P Q g) (Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_integral_greenOp_apply hA hPQ hG hg_cont hg_bound ht).continuousWithinAt

private noncomputable def auxWOperator {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (x : ℝ → EuclideanSpace ℝ (Fin d))
    (hx_cont : ContinuousOn x (Ici 0))
    (w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)) :
    Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d) :=
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ f s (x s + w ⟨max s 0, le_max_right s 0⟩)
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hsum : ContinuousOn (fun s ↦ x s + w ⟨max s 0, le_max_right s 0⟩) (Ici 0) := by
      refine hx_cont.add ?_
      have hsub : Continuous fun s : ℝ ↦ (⟨max s 0, le_max_right s 0⟩ : Ici (0 : ℝ)) :=
        Continuous.subtype_mk (continuous_id.max continuous_const) _
      exact (w.continuous.comp hsub).continuousOn
    exact hf.continuousOn.comp (continuousOn_id.prodMk hsum) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s := fun s hs ↦ hf.norm_le hs _
  { toFun := fun t ↦ greenOpBCF A P Q g (t : ℝ)
    continuous_toFun :=
      (continuousOn_greenOpBCF hA hPQ hG_u hg_cont hg_bound).comp_continuous
        continuous_subtype_val fun t ↦ t.2
    map_bounded' := by
      refine ⟨p + p, fun t₁ t₂ ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_integral_greenOp_apply_le hG_u (fun s hs ↦ hf.nonneg_u hs) hg_bound t₁.2
      have h2 := norm_integral_greenOp_apply_le hG_u (fun s hs ↦ hf.nonneg_u hs) hg_bound t₂.2
      exact (norm_sub_le _ _).trans (add_le_add h1 h2) }

private lemma auxWOperator_apply {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (x : ℝ → EuclideanSpace ℝ (Fin d))
    (hx_cont : ContinuousOn x (Ici 0))
    (w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)) (t : Ici (0 : ℝ)) :
    auxWOperator hA hPQ hG_u hf x hx_cont w t =
      ∫ s in Ici 0, greenOp A P Q (t : ℝ) s (f s (x s + w ⟨max s 0, le_max_right s 0⟩)) := rfl

private lemma contractingWith_auxWOperator {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (x : ℝ → EuclideanSpace ℝ (Fin d))
    (hx_cont : ContinuousOn x (Ici 0)) :
    ContractingWith (max q 0).toNNReal (auxWOperator hA hPQ hG_u hf x hx_cont) := by
  have hq_lt : (max q 0).toNNReal < 1 := Real.toNNReal_lt_one.mpr (max_lt hG_v.lt_one zero_lt_one)
  refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right q 0),
    BoundedContinuousFunction.dist_le (mul_nonneg (le_max_right q 0) dist_nonneg)]
  intro t
  rw [dist_eq_norm, auxWOperator_apply, auxWOperator_apply]
  have hcont (w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)) :
      ContinuousOn (fun s ↦ f s (x s + w ⟨max s 0, le_max_right s 0⟩)) (Ici 0) := by
    have hsum : ContinuousOn (fun s ↦ x s + w ⟨max s 0, le_max_right s 0⟩) (Ici 0) :=
      hx_cont.add ((w.continuous.comp (Continuous.subtype_mk
        (continuous_id.max continuous_const) _)).continuousOn)
    exact hf.continuousOn.comp (continuousOn_id.prodMk hsum) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hi1 := integrableOn_greenOp_apply hA hPQ hG_u (hcont w₁)
    (fun s hs ↦ hf.norm_le hs _) t.2
  have hi2 := integrableOn_greenOp_apply hA hPQ hG_u (hcont w₂)
    (fun s hs ↦ hf.norm_le hs _) t.2
  rw [← integral_sub hi1 hi2]
  have hsub_eq : ∀ s ∈ Ici (0 : ℝ),
      greenOp A P Q (t : ℝ) s (f s (x s + w₁ ⟨max s 0, le_max_right s 0⟩)) -
        greenOp A P Q (t : ℝ) s (f s (x s + w₂ ⟨max s 0, le_max_right s 0⟩)) =
      greenOp A P Q (t : ℝ) s
        (f s (x s + w₁ ⟨max s 0, le_max_right s 0⟩) -
          f s (x s + w₂ ⟨max s 0, le_max_right s 0⟩)) := fun s _ ↦ (map_sub _ _ _).symm
  have hdiff_bound : ∀ s ≥ 0,
      ‖f s (x s + w₁ ⟨max s 0, le_max_right s 0⟩) -
        f s (x s + w₂ ⟨max s 0, le_max_right s 0⟩)‖ ≤ v s * dist w₁ w₂ := fun s hs ↦ by
    calc ‖f s (x s + w₁ ⟨max s 0, le_max_right s 0⟩) -
          f s (x s + w₂ ⟨max s 0, le_max_right s 0⟩)‖
        ≤ v s * ‖(x s + w₁ ⟨max s 0, le_max_right s 0⟩) -
            (x s + w₂ ⟨max s 0, le_max_right s 0⟩)‖ := hf.norm_sub_le hs _ _
      _ = v s * dist (w₁ ⟨max s 0, le_max_right s 0⟩) (w₂ ⟨max s 0, le_max_right s 0⟩) := by
            rw [add_sub_add_left_eq_sub, dist_eq_norm]
      _ ≤ v s * dist w₁ w₂ :=
            mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
              (hf.nonneg_v hs)
  have hint_norm : IntegrableOn (fun s ↦ ‖greenOp A P Q (t : ℝ) s‖ * (v s * dist w₁ w₂)) (Ici 0) :=
    ((integrableOn_greenOp_bound hG_v.hasBoundedGreenIntegral t.2).1.mul_const (dist w₁ w₂)).congr
      (Eventually.of_forall fun s ↦ by ring)
  have hle_q : ∫ s in Ici 0, ‖greenOp A P Q (t : ℝ) s‖ * (v s * dist w₁ w₂) ≤
      max q 0 * dist w₁ w₂ := by
    have hq_int : ∫ s in Ici 0, ‖greenOp A P Q (t : ℝ) s‖ * v s ≤ q :=
      (integrableOn_greenOp_bound hG_v.hasBoundedGreenIntegral t.2).2
    calc ∫ s in Ici 0, ‖greenOp A P Q (t : ℝ) s‖ * (v s * dist w₁ w₂)
        = ∫ s in Ici 0, (‖greenOp A P Q (t : ℝ) s‖ * v s) * dist w₁ w₂ := by
            refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by ring
      _ = (∫ s in Ici 0, ‖greenOp A P Q (t : ℝ) s‖ * v s) * dist w₁ w₂ :=
            integral_mul_const _ _
      _ ≤ q * dist w₁ w₂ := mul_le_mul_of_nonneg_right hq_int dist_nonneg
      _ ≤ max q 0 * dist w₁ w₂ := mul_le_mul_of_nonneg_right (le_max_left q 0) dist_nonneg
  calc ‖∫ s in Ici 0,
        (greenOp A P Q (t : ℝ) s (f s (x s + w₁ ⟨max s 0, le_max_right s 0⟩)) -
          greenOp A P Q (t : ℝ) s (f s (x s + w₂ ⟨max s 0, le_max_right s 0⟩)))‖
      ≤ ∫ s in Ici 0, ‖greenOp A P Q (t : ℝ) s (f s (x s + w₁ ⟨max s 0, le_max_right s 0⟩)) -
          greenOp A P Q (t : ℝ) s (f s (x s + w₂ ⟨max s 0, le_max_right s 0⟩))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ici 0, ‖greenOp A P Q (t : ℝ) s‖ * (v s * dist w₁ w₂) := by
          refine setIntegral_mono_on (hi1.sub hi2).norm hint_norm measurableSet_Ici fun s hs ↦ ?_
          rw [hsub_eq s hs]
          exact ((greenOp A P Q (t : ℝ) s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hdiff_bound s hs) (norm_nonneg _))
    _ ≤ max q 0 * dist w₁ w₂ := hle_q

private lemma exists_unique_fixed_auxW_of_continuous {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ContinuousOn x (Ici 0)) :
    ∃! w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d),
      auxWOperator hA hPQ hG_u hf x hx_cont w = w := by
  have hC := contractingWith_auxWOperator hA hPQ hG_u hG_v hf x hx_cont
  let T := auxWOperator hA hPQ hG_u hf x hx_cont
  refine ⟨hC.fixedPoint T, hC.fixedPoint_isFixedPt, fun w hw ↦ hC.fixedPoint_unique hw⟩

/-- Predicate characterizing a bounded continuous solution `w : [0, ∞) →ᵇ ℝ^d` to the
Green fixed-point equation `w(t) = ∫₀^∞ G(t, s) f(s, x(s) + w(s)) ds`. -/
def IsAuxWSol {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d))
    (w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ r (hr : 0 ≤ r),
    IntegrableOn (fun s ↦ greenOp A P Q r s (f s (x s + w ⟨max s 0, le_max_right s 0⟩))) (Ici 0) ∧
    w ⟨r, hr⟩ = ∫ s in Ici 0, greenOp A P Q r s (f s (x s + w ⟨max s 0, le_max_right s 0⟩))

lemma isAuxWSol_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d))
    (w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)) :
    IsAuxWSol A P Q f x w =
      (∀ r (hr : 0 ≤ r),
        IntegrableOn
          (fun s ↦ greenOp A P Q r s (f s (x s + w ⟨max s 0, le_max_right s 0⟩))) (Ici 0) ∧
        w ⟨r, hr⟩ =
          ∫ s in Ici 0, greenOp A P Q r s (f s (x s + w ⟨max s 0, le_max_right s 0⟩))) := rfl

@[simp, grind =]
lemma isAuxWSol_iff {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)} :
    IsAuxWSol A P Q f x w ↔
      ∀ r (hr : 0 ≤ r),
        IntegrableOn
          (fun s ↦ greenOp A P Q r s (f s (x s + w ⟨max s 0, le_max_right s 0⟩))) (Ici 0) ∧
        w ⟨r, hr⟩ =
          ∫ s in Ici 0, greenOp A P Q r s (f s (x s + w ⟨max s 0, le_max_right s 0⟩)) := Iff.rfl

/-- Auxiliary bounded continuous map `w*(t; (τ, ξ))` (`\label{166}`): for `t ≥ 0`, the unique
bounded continuous solution on `[0, ∞)` of `w(t) = ∫₀^∞ G(t, s) f(s, X(s, τ) ξ + w(s)) ds`. -/
noncomputable def auxW {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d), IsAuxWSol A P Q f (linearSol A τ ξ) w)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h ⟨max t 0, le_max_right t 0⟩) (fun _ ↦ 0)

lemma auxW_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    auxW A P Q f τ ξ t =
      @dite _ (∃ w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d), IsAuxWSol A P Q f (linearSol A τ ξ) w)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h ⟨max t 0, le_max_right t 0⟩) (fun _ ↦ 0) := rfl

/-- Auxiliary bounded continuous map `z*(t; (τ, η))`:
`z*(t; (τ, η)) = -∫₀^∞ G(t, s) f(s, y(s, τ, η)) ds`. -/
noncomputable def auxZ {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  -∫ s in Ici 0, greenOp A P Q t s (f s (quasilinearSol A f τ η s))

lemma auxZ_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    auxZ A P Q f τ η t =
      -∫ s in Ici 0, greenOp A P Q t s (f s (quasilinearSol A f τ η s)) := rfl

/-- Forward topological equivalence conjugacy `H(τ, ξ) = ξ + w*(τ; (τ, ξ))` (`\label{160}`). -/
noncomputable def forwardConj {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ξ + auxW A P Q f τ ξ τ

lemma forwardConj_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    forwardConj A P Q f τ ξ = ξ + auxW A P Q f τ ξ τ := rfl

/-- Backward topological equivalence conjugacy `G(τ, η) = η + z*(τ; (τ, η))` (`\label{161}`). -/
noncomputable def backwardConj {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  η + auxZ A P Q f τ η τ

lemma backwardConj_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) :
    backwardConj A P Q f τ η = η + auxZ A P Q f τ η τ := rfl

private lemma isAuxWSol_iff_eq_auxWOperator {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ContinuousOn x (Ici 0))
    {w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d)} :
    IsAuxWSol A P Q f x w ↔ auxWOperator hA hPQ hG_u hf x hx_cont w = w := by
  constructor
  · intro hw
    ext t i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) (hw t.1 t.2).2.symm
  · intro hw r hr
    have hcont : ContinuousOn (fun s ↦ f s (x s + w ⟨max s 0, le_max_right s 0⟩)) (Ici 0) := by
      have hsum : ContinuousOn (fun s ↦ x s + w ⟨max s 0, le_max_right s 0⟩) (Ici 0) :=
        hx_cont.add ((w.continuous.comp (Continuous.subtype_mk
          (continuous_id.max continuous_const) _)).continuousOn)
      exact hf.continuousOn.comp (continuousOn_id.prodMk hsum) fun s hs ↦ ⟨hs, mem_univ _⟩
    refine ⟨integrableOn_greenOp_apply hA hPQ hG_u hcont (fun s hs ↦ hf.norm_le hs _) hr, ?_⟩
    have hpt := congrArg (fun u' : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d) ↦ u' ⟨r, hr⟩) hw
    simpa [auxWOperator_apply] using hpt.symm

private lemma exists_unique_isAuxWSol {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ContinuousOn x (Ici 0)) :
    ∃! w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d), IsAuxWSol A P Q f x w := by
  obtain ⟨w, hw, hw_uniq⟩ := exists_unique_fixed_auxW_of_continuous hA hPQ hG_u hG_v hf hx_cont
  refine ⟨w, (isAuxWSol_iff_eq_auxWOperator hA hPQ hG_u hf hx_cont).mpr hw, fun w' hw' ↦ ?_⟩
  exact hw_uniq w' ((isAuxWSol_iff_eq_auxWOperator hA hPQ hG_u hf hx_cont).mp hw')

private lemma isAuxWSol_auxW {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d),
      IsAuxWSol A P Q f (linearSol A τ ξ) w ∧
      (∀ t (ht : 0 ≤ t), auxW A P Q f τ ξ t = w ⟨t, ht⟩) := by
  have hx_cont : ContinuousOn (linearSol A τ ξ) (Ici 0) :=
    ((continuous_transitionOp_fst hA τ).clm_apply continuous_const).continuousOn
  have hex : ∃ w : Ici (0 : ℝ) →ᵇ EuclideanSpace ℝ (Fin d),
      IsAuxWSol A P Q f (linearSol A τ ξ) w :=
    (exists_unique_isAuxWSol hA hPQ hG_u hG_v hf hx_cont).exists
  refine ⟨Classical.choose hex, Classical.choose_spec hex, fun t ht ↦ ?_⟩
  rw [auxW_def, dite_eq_left hex]
  congr 1
  ext
  exact max_eq_left ht

/-- Integral equation for `auxW` on `[0, ∞)`:
`w*(t; (τ, ξ)) = ∫₀^∞ G(t, s) f(s, X(s, τ) ξ + w*(s; (τ, ξ))) ds` for `t ≥ 0`. -/
theorem auxW_eq_integral {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    {τ t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin d)) :
    auxW A P Q f τ ξ t =
      ∫ s in Ici 0, greenOp A P Q t s (f s (linearSol A τ ξ s + auxW A P Q f τ ξ s)) := by
  obtain ⟨w, hw, hw_eq⟩ := isAuxWSol_auxW hA hPQ hG_u hG_v hf τ ξ
  rw [hw_eq t ht, (hw t ht).2]
  refine setIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs
  rw [hw_eq s hs0]
  simp [max_eq_left hs0]

/-- Norm bound `‖w*(t; (τ, ξ))‖ ≤ p` for `t ≥ 0` under `(c1)`–`(c3)`. -/
theorem norm_auxW_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    {τ t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖auxW A P Q f τ ξ t‖ ≤ p := by
  rw [auxW_eq_integral hA hPQ hG_u hG_v hf ht ξ]
  exact norm_integral_greenOp_apply_le hG_u (fun s hs ↦ hf.nonneg_u hs)
    (fun s hs ↦ hf.norm_le hs _) ht

/-- Norm bound `‖z*(t; (τ, η))‖ ≤ p` for `t ≥ 0` under `(c2)`. -/
theorem norm_auxZ_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    {τ t : ℝ} (ht : 0 ≤ t) (η : EuclideanSpace ℝ (Fin d)) :
    ‖auxZ A P Q f τ η t‖ ≤ p := by
  rw [auxZ_def, norm_neg]
  exact norm_integral_greenOp_apply_le hG_u (fun s hs ↦ hf.nonneg_u hs)
    (fun s hs ↦ hf.norm_le hs _) ht

/-- Continuity of `t ↦ w*(t; (τ, ξ))` on `[0, ∞)` under `(c1)`–`(c3)`. -/
theorem continuousOn_auxW {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (auxW A P Q f τ ξ) (Ici 0) := by
  obtain ⟨w, _, hw_eq⟩ := isAuxWSol_auxW hA hPQ hG_u hG_v hf τ ξ
  have hc : ContinuousOn (fun t ↦ w ⟨max t 0, le_max_right t 0⟩) (Ici 0) :=
    (w.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)).continuousOn
  refine hc.congr fun t ht ↦ ?_
  dsimp only
  rw [hw_eq t ht]
  simp [max_eq_left ht]

/-- Continuity of `t ↦ z*(t; (τ, η))` on `[0, ∞)` under `(c1)`–`(c2)`. -/
theorem continuousOn_auxZ {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (auxZ A P Q f τ η) (Ici 0) := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ -(f s (quasilinearSol A f τ η s))
  have hy_cont : ContinuousOn (quasilinearSol A f τ η) (Ici 0) := fun s hs ↦
    (hasDerivWithinAt_quasilinearSol_of_integrable hA hf hv_loc hτ hs η).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf.continuousOn.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).neg
  have hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s := fun s hs ↦ by simpa [g] using hf.norm_le hs _
  have hc := continuousOn_greenOpBCF hA hPQ hG_u hg_cont hg_bound
  refine hc.congr fun t ht ↦ ?_
  rw [auxZ_def, greenOpBCF, ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  simp [g]

/-- Cocycle invariance of `auxW`: `w*(t; (s, X(s, τ) ξ)) = w*(t; (τ, ξ))` for all `t`. -/
theorem auxW_comp_linearSol {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContinuousOn A (Ici 0))
    (s τ t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    auxW A P Q f s (linearSol A τ ξ s) t = auxW A P Q f τ ξ t := by
  have hlin : linearSol A s (linearSol A τ ξ s) = linearSol A τ ξ := by
    ext r i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) (linearSol_comp hA r s τ ξ)
  rw [auxW_def, auxW_def, hlin]

/-- Cocycle invariance of `auxZ` (`\label{164}`):
`z*(t; (s, y(s, τ, η))) = z*(t; (τ, η))` for all `s, τ ≥ 0`. -/
theorem auxZ_comp_quasilinearSol {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    auxZ A P Q f s (quasilinearSol A f τ η s) t = auxZ A P Q f τ η t := by
  rw [auxZ_def, auxZ_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
  rw [quasilinearSol_comp_of_integrable hA hf hv_loc hr hs hτ η]

/-- Differential equation satisfied by `t ↦ X(t, τ) ξ + w*(t; (τ, ξ))`: it is a global
solution of `y' = A(t) y + f(t, y)` on `[0, ∞)` passing through `H(τ, ξ)` at `t = τ`. -/
theorem isQuasilinearSolOn_linearSol_add_auxW {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsQuasilinearSolOn A f (Ici 0) (fun t ↦ linearSol A τ ξ t + auxW A P Q f τ ξ t) := by
  let x := linearSol A τ ξ
  let w := auxW A P Q f τ ξ
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ f s (x s + w s)
  have hx_sol : IsLinearSolOn A (Ici 0) x := isLinearSolOn_linearSol hA τ ξ
  have hx_cont : ContinuousOn x (Ici 0) :=
    ((continuous_transitionOp_fst hA τ).clm_apply continuous_const).continuousOn
  have hw_cont : ContinuousOn w (Ici 0) := continuousOn_auxW hA hPQ hG_u hG_v hf τ ξ
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf.continuousOn.comp (continuousOn_id.prodMk (hx_cont.add hw_cont)) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s := fun s hs ↦ hf.norm_le hs _
  have hw_deriv : ∀ t ≥ 0, HasDerivWithinAt w (A t (w t) + g t) (Ici 0) t := fun t ht ↦ by
    have hd := hasDerivWithinAt_integral_greenOp_apply hA hPQ hG_u hg_cont hg_bound ht
    have heq : EqOn (fun r ↦ ∫ s in Ici 0, greenOp A P Q r s (g s)) w (Ici 0) := fun r hr ↦
      (auxW_eq_integral hA hPQ hG_u hG_v hf hr ξ).symm
    refine (hd.congr heq.symm (heq ht).symm).congr_deriv ?_
    rw [← heq ht]
  intro t ht
  have hsum := (hx_sol t ht).add (hw_deriv t ht)
  refine hsum.congr_deriv ?_
  rw [map_add]
  abel

/-- Differential equation satisfied by `t ↦ y(t, τ, η) + z*(t; (τ, η))`: it is a global
solution of `x' = A(t) x` on `[0, ∞)` passing through `G(τ, η)` at `t = τ`. -/
theorem isLinearSolOn_quasilinearSol_add_auxZ {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    IsLinearSolOn A (Ici 0) (fun t ↦ quasilinearSol A f τ η t + auxZ A P Q f τ η t) := by
  let y := quasilinearSol A f τ η
  let z := auxZ A P Q f τ η
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ -(f s (y s))
  have hy_sol := isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc hτ η
  have hy_cont : ContinuousOn y (Ici 0) := fun t ht ↦ (hy_sol t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hf.continuousOn.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).neg
  have hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s := fun s hs ↦ by simpa [g] using hf.norm_le hs _
  have hz_deriv : ∀ t ≥ 0, HasDerivWithinAt z (A t (z t) - f t (y t)) (Ici 0) t := fun t ht ↦ by
    have hd := hasDerivWithinAt_integral_greenOp_apply hA hPQ hG_u hg_cont hg_bound ht
    have heq : EqOn (fun r ↦ ∫ s in Ici 0, greenOp A P Q r s (g s)) z (Ici 0) := fun r _ ↦ by
      change (∫ s in Ici 0, greenOp A P Q r s (-f s (y s))) =
        -∫ s in Ici 0, greenOp A P Q r s (f s (y s))
      rw [← MeasureTheory.integral_neg]
      refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
      exact map_neg (greenOp A P Q r s) (f s (y s))
    refine (hd.congr heq.symm (heq ht).symm).congr_deriv ?_
    rw [← heq ht]
    simp only [g, sub_eq_add_neg]
  intro t ht
  have hsum := (hy_sol t ht).add (hz_deriv t ht)
  refine hsum.congr_deriv ?_
  rw [map_add]
  abel

/-- Explicit `t = 0` representation of `G(τ, η)` (`\label{169}`):
`G(τ, η) = X(τ, 0) (y(0, τ, η) + z*(0; (τ, η)))` for all `τ ≥ 0`. -/
theorem backwardConj_eq_transitionOp_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    backwardConj A P Q f τ η =
      transitionOp A τ 0 (quasilinearSol A f τ η 0 + auxZ A P Q f τ η 0) := by
  let y := quasilinearSol A f τ η
  have hduh := transitionOp_quasilinearSol_eq hA hf hv_loc le_rfl hτ η
  have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦
    (hasDerivWithinAt_quasilinearSol_of_integrable hA hf hv_loc hτ hs η).continuousWithinAt
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ f s (y s)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf.continuousOn.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hg_bound : ∀ s ≥ 0, ‖g s‖ ≤ u s := fun s hs ↦ hf.norm_le hs _
  have hgreen := integral_greenOp_apply_eq hA hPQ hG_u hg_cont hg_bound hτ
  have hgreen0 := integral_greenOp_apply_zero hA hPQ hG_u hg_cont hg_bound
  have hint_duhamel : IntervalIntegrable (fun s ↦ transitionOp A 0 s (g s)) volume 0 τ :=
    (((continuous_transitionOp_snd hA 0).continuousOn).clm_apply hg_cont).mono
      (by rw [uIcc_of_le hτ]; exact Icc_subset_Ici_self) |>.intervalIntegrable
  have h0_split : (∫ s in (0 : ℝ)..τ, transitionOp A τ 0 (transitionOp A 0 s (g s))) =
      ∫ s in (0 : ℝ)..τ, transitionOp A τ s (g s) :=
    intervalIntegral.integral_congr fun s _ ↦ transitionOp_comp_apply hA τ 0 s (g s)
  have h0_eq : transitionOp A τ 0 (y 0) = η - ∫ s in (0 : ℝ)..τ, transitionOp A τ s (g s) := hduh
  rw [backwardConj_def, auxZ_def, auxZ_def, hgreen, hgreen0, map_add, map_neg, neg_neg,
    map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_duhamel, h0_split]
  dsimp only [y, g] at h0_eq ⊢
  rw [h0_eq]
  abel

/-- Intertwining property of `H` (`\label{162}`):
`H(t, X(t, τ) ξ) = y(t, τ, H(τ, ξ))` for all `t, τ ≥ 0` and `ξ ∈ ℝ^d`. -/
theorem forwardConj_linearSol {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (ξ : EuclideanSpace ℝ (Fin d)) :
    forwardConj A P Q f t (linearSol A τ ξ t) =
      quasilinearSol A f τ (forwardConj A P Q f τ ξ) t := by
  rw [forwardConj_def, auxW_comp_linearSol hA t τ t ξ]
  have hsol := isQuasilinearSolOn_linearSol_add_auxW hA hPQ hG_u hG_v hf τ ξ
  have heq := eq_quasilinearSol_of_isQuasilinearSolOn_of_integrable hA hf hv_loc hsol hτ ht
  simpa [linearSol_init, forwardConj_def] using heq

/-- Intertwining property of `G` (`\label{163}`):
`G(t, y(t, τ, η)) = X(t, τ) G(τ, η)` for all `t, τ ≥ 0` and `η ∈ ℝ^d`. -/
theorem backwardConj_quasilinearSol {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    backwardConj A P Q f t (quasilinearSol A f τ η t) =
      linearSol A τ (backwardConj A P Q f τ η) t := by
  rw [backwardConj_def, auxZ_comp_quasilinearSol hA hf hv_loc ht hτ η t]
  have hsol := isLinearSolOn_quasilinearSol_add_auxZ hA hPQ hG_u hf hv_loc hτ η
  have heq := eq_linearSol_of_isLinearSolOn hA hsol hτ ht
  simpa [quasilinearSol_init, backwardConj_def] using heq

/-- Left inverse identity `H(τ, G(τ, η)) = η` for all `τ ≥ 0` and `η ∈ ℝ^d`. -/
theorem forwardConj_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    forwardConj A P Q f τ (backwardConj A P Q f τ η) = η := by
  let y := quasilinearSol A f τ η
  let ω : ℝ → ℝ := fun t ↦ ‖forwardConj A P Q f t (backwardConj A P Q f t (y t)) - y t‖
  have hω_le : ∀ t ≥ 0, ω t ≤ p + p := fun t ht ↦ by
    have h1 : ‖forwardConj A P Q f t (backwardConj A P Q f t (y t)) -
        backwardConj A P Q f t (y t)‖ ≤ p := by
      simpa [forwardConj_def] using
        norm_auxW_le hA hPQ hG_u hG_v hf ht (backwardConj A P Q f t (y t))
    have h2 : ‖backwardConj A P Q f t (y t) - y t‖ ≤ p := by
      simpa [backwardConj_def] using norm_auxZ_le hG_u hf ht (y t)
    simpa [ω] using (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  set S : ℝ := sSup (ω '' Ici 0)
  have hS_bdd : BddAbove (ω '' Ici 0) := ⟨p + p, by rintro _ ⟨t, ht, rfl⟩; exact hω_le t ht⟩
  have hS_nn : 0 ≤ S := le_trans (norm_nonneg _) (le_csSup hS_bdd ⟨0, le_rfl, rfl⟩)
  have hω_contr : ∀ t ≥ 0, ω t ≤ max q 0 * S := fun t ht ↦ by
    have hG_sol : ∀ s ≥ 0, backwardConj A P Q f s (y s) =
        linearSol A t (backwardConj A P Q f t (y t)) s := fun s hs ↦ by
      rw [backwardConj_quasilinearSol hA hPQ hG_u hf hv_loc hs hτ η,
        backwardConj_quasilinearSol hA hPQ hG_u hf hv_loc ht hτ η]
      exact (linearSol_comp hA s t τ (backwardConj A P Q f τ η)).symm
    have hH_expand : forwardConj A P Q f t (backwardConj A P Q f t (y t)) =
        y t + auxZ A P Q f t (y t) t +
          auxW A P Q f t (backwardConj A P Q f t (y t)) t := by
      rw [forwardConj_def, backwardConj_def]
    have hW_int := auxW_eq_integral hA hPQ hG_u hG_v hf (τ := t) ht
      (backwardConj A P Q f t (y t))
    have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦
      (hasDerivWithinAt_quasilinearSol_of_integrable hA hf hv_loc hτ hs η).continuousWithinAt
    have hint1 : IntegrableOn
        (fun s ↦ greenOp A P Q t s
          (f s (linearSol A t (backwardConj A P Q f t (y t)) s +
            auxW A P Q f t (backwardConj A P Q f t (y t)) s))) (Ici 0) := by
      refine integrableOn_greenOp_apply hA hPQ hG_u ?_ (fun s hs ↦ hf.norm_le hs _) ht
      have hx_c : ContinuousOn (linearSol A t (backwardConj A P Q f t (y t))) (Ici 0) :=
        ((continuous_transitionOp_fst hA t).clm_apply continuous_const).continuousOn
      have hw_c := continuousOn_auxW hA hPQ hG_u hG_v hf t (backwardConj A P Q f t (y t))
      exact hf.continuousOn.comp (continuousOn_id.prodMk (hx_c.add hw_c))
        fun s hs ↦ ⟨hs, mem_univ _⟩
    have hint2 : IntegrableOn (fun s ↦ greenOp A P Q t s (f s (y s))) (Ici 0) := by
      refine integrableOn_greenOp_apply hA hPQ hG_u ?_ (fun s hs ↦ hf.norm_le hs _) ht
      exact hf.continuousOn.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hcongr : EqOn
        (fun s ↦ greenOp A P Q t s
          (f s (linearSol A t (backwardConj A P Q f t (y t)) s +
            auxW A P Q f t (backwardConj A P Q f t (y t)) s)) -
          greenOp A P Q t s (f s (y s)))
        (fun s ↦ greenOp A P Q t s
          (f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s)))
        (Ici 0) := fun s hs ↦ by
      dsimp only
      rw [← map_sub]
      congr 2
      rw [← hG_sol s hs, ← auxW_comp_linearSol hA s t s (backwardConj A P Q f t (y t)),
        hG_sol s hs, forwardConj_def]
    have hdiff_eq : forwardConj A P Q f t (backwardConj A P Q f t (y t)) - y t =
        ∫ s in Ici 0, greenOp A P Q t s
          (f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s)) := by
      rw [hH_expand, add_assoc, add_sub_cancel_left,
        auxZ_comp_quasilinearSol hA hf hv_loc ht hτ η t, auxZ_def, hW_int, add_comm,
        ← sub_eq_add_neg, ← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ici hcongr
    have hint_diff : IntegrableOn
        (fun s ↦ greenOp A P Q t s
          (f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s))) (Ici 0) :=
      (hint1.sub hint2).congr_fun hcongr measurableSet_Ici
    have hint_bound : IntegrableOn (fun s ↦ ‖greenOp A P Q t s‖ * (v s * S)) (Ici 0) :=
      ((integrableOn_greenOp_bound hG_v.hasBoundedGreenIntegral ht).1.mul_const S).congr
        (Eventually.of_forall fun s ↦ by ring)
    calc ω t = ‖∫ s in Ici 0, greenOp A P Q t s
            (f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s))‖ := by
          rw [← hdiff_eq]
      _ ≤ ∫ s in Ici 0, ‖greenOp A P Q t s
            (f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ici 0, ‖greenOp A P Q t s‖ * (v s * S) := by
            refine setIntegral_mono_on hint_diff.norm hint_bound measurableSet_Ici fun s hs ↦ ?_
            calc ‖greenOp A P Q t s
                    (f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s))‖
                ≤ ‖greenOp A P Q t s‖ *
                    ‖f s (forwardConj A P Q f s (backwardConj A P Q f s (y s))) - f s (y s)‖ :=
                    (greenOp A P Q t s).le_opNorm _
              _ ≤ ‖greenOp A P Q t s‖ * (v s * ω s) :=
                    mul_le_mul_of_nonneg_left (hf.norm_sub_le hs _ _) (norm_nonneg _)
              _ ≤ ‖greenOp A P Q t s‖ * (v s * S) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨s, hs, rfl⟩) (hf.nonneg_v hs))
                      (norm_nonneg _)
      _ = ∫ s in Ici 0, (‖greenOp A P Q t s‖ * v s) * S := by
            refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by ring
      _ = (∫ s in Ici 0, ‖greenOp A P Q t s‖ * v s) * S := integral_mul_const _ _
      _ ≤ q * S := mul_le_mul_of_nonneg_right
            (integrableOn_greenOp_bound hG_v.hasBoundedGreenIntegral ht).2 hS_nn
      _ ≤ max q 0 * S := mul_le_mul_of_nonneg_right (le_max_left q 0) hS_nn
  have hS_le : S ≤ max q 0 * S := csSup_le ⟨ω 0, 0, le_rfl, rfl⟩ (by
    rintro _ ⟨t, ht, rfl⟩
    exact hω_contr t ht)
  have hS_zero : S = 0 := by
    by_contra hne
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hne)
    have hlt : max q 0 * S < 1 * S :=
      mul_lt_mul_of_pos_right (max_lt hG_v.lt_one zero_lt_one) hS_pos
    linarith
  have hω_τ : ω τ = 0 := le_antisymm ((le_csSup hS_bdd ⟨τ, hτ, rfl⟩).trans_eq hS_zero)
    (norm_nonneg _)
  have hzero : forwardConj A P Q f τ (backwardConj A P Q f τ (y τ)) - y τ = 0 :=
    norm_eq_zero.mp hω_τ
  simpa [y, quasilinearSol_init] using sub_eq_zero.mp hzero

/-- Right inverse identity `G(τ, H(τ, ξ)) = ξ` for all `τ ≥ 0` and `ξ ∈ ℝ^d`. -/
theorem backwardConj_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (ξ : EuclideanSpace ℝ (Fin d)) :
    backwardConj A P Q f τ (forwardConj A P Q f τ ξ) = ξ := by
  have hW_int := auxW_eq_integral hA hPQ hG_u hG_v hf (τ := τ) hτ ξ
  have hcongr : EqOn
      (fun s ↦ greenOp A P Q τ s (f s (linearSol A τ ξ s + auxW A P Q f τ ξ s)))
      (fun s ↦ greenOp A P Q τ s (f s (quasilinearSol A f τ (forwardConj A P Q f τ ξ) s)))
      (Ici 0) := fun s hs ↦ by
    dsimp only
    congr 2
    rw [← auxW_comp_linearSol hA s τ s ξ, ← forwardConj_def,
      forwardConj_linearSol hA hPQ hG_u hG_v hf hv_loc hs hτ ξ]
  rw [backwardConj_def, auxZ_def, ← setIntegral_congr_fun measurableSet_Ici hcongr, ← hW_int,
    forwardConj_def]
  abel

/-- Continuity of `η ↦ z*(t; (τ, η))` via Lebesgue's dominated convergence theorem. -/
theorem continuous_auxZ_state {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    Continuous (fun η ↦ auxZ A P Q f τ η t) := by
  rw [continuous_iff_seqContinuous]
  intro ηs η₀ hη
  have hlim : Tendsto
      (fun n ↦ ∫ s in Ici 0, greenOp A P Q t s (f s (quasilinearSol A f τ (ηs n) s)))
      atTop (𝓝 (∫ s in Ici 0, greenOp A P Q t s (f s (quasilinearSol A f τ η₀ s)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ ‖greenOp A P Q t s‖ * u s) ?_ (integrableOn_greenOp_bound hG_u ht).1 ?_ ?_
    · intro n
      refine (integrableOn_greenOp_apply hA hPQ hG_u ?_ (fun s hs ↦ hf.norm_le hs _) ht).1
      have hy_c : ContinuousOn (quasilinearSol A f τ (ηs n)) (Ici 0) := fun s hs ↦
        (hasDerivWithinAt_quasilinearSol_of_integrable hA hf hv_loc hτ hs
          (ηs n)).continuousWithinAt
      exact hf.continuousOn.comp (continuousOn_id.prodMk hy_c) fun s hs ↦ ⟨hs, mem_univ _⟩
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact ((greenOp A P Q t s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hf.norm_le hs _) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      have hsol_cont : Continuous (fun η ↦ quasilinearSol A f τ η s) :=
        continuous_quasilinearSol_state_of_integrable hA hf hv_loc hs hτ
      have hf_cont : Continuous (fun η ↦ f s (quasilinearSol A f τ η s)) :=
        (hf.continuousOn.comp_continuous (continuous_const.prodMk hsol_cont)
          fun η ↦ ⟨hs, mem_univ _⟩)
      exact ((greenOp A P Q t s).continuous.comp hf_cont).continuousAt.tendsto.comp hη
  exact hlim.neg

/-- Continuity of `η ↦ G(τ, η)` for every `τ ≥ 0`. -/
theorem continuous_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (backwardConj A P Q f τ) :=
  continuous_id.add (continuous_auxZ_state hA hPQ hG_u hf hv_loc hτ hτ)

/-- `G(τ, ·)` is a proper map on `ℝ^d` because `‖G(τ, η) - η‖ ≤ p` implies coercivity
`‖G(τ, η)‖ → ∞` as `‖η‖ → ∞`. -/
theorem isProperMap_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsProperMap (backwardConj A P Q f τ) := by
  refine isProperMap_iff_tendsto_cocompact.mpr
    ⟨continuous_backwardConj hA hPQ hG_u hf hv_loc hτ, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have hsub : Tendsto (fun η ↦ ‖η‖ - p) (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop :=
    tendsto_atTop_add_const_right _ (-p) tendsto_norm_cobounded_atTop
  refine tendsto_atTop_mono (fun η ↦ ?_) hsub
  have hle : ‖backwardConj A P Q f τ η - η‖ ≤ p := by
    simpa [backwardConj_def] using norm_auxZ_le hG_u hf hτ η
  have htri : ‖η‖ ≤ ‖backwardConj A P Q f τ η‖ + ‖backwardConj A P Q f τ η - η‖ := by
    calc ‖η‖ = ‖backwardConj A P Q f τ η - (backwardConj A P Q f τ η - η)‖ := by
          congr 1; abel
      _ ≤ ‖backwardConj A P Q f τ η‖ + ‖backwardConj A P Q f τ η - η‖ := norm_sub_le _ _
  linarith

/-- Continuity of `ξ ↦ H(τ, ξ)` and homeomorphism property of `H(τ, ·)` and `G(τ, ·)` for every
`τ ≥ 0`: since `G(τ, ·)` is a continuous proper bijection on `ℝ^d`, it is a homeomorphism, and its
two-sided inverse `H(τ, ·)` is continuous and a homeomorphism. -/
theorem isHomeomorph_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsHomeomorph (backwardConj A P Q f τ) := by
  have hprop := isProperMap_backwardConj hA hPQ hG_u hf hv_loc hτ
  have hbij : Function.Bijective (backwardConj A P Q f τ) := by
    refine ⟨fun η₁ η₂ h ↦ ?_, fun ξ ↦ ⟨forwardConj A P Q f τ ξ,
      backwardConj_forwardConj hA hPQ hG_u hG_v hf hv_loc hτ ξ⟩⟩
    have h1 := congrArg (forwardConj A P Q f τ) h
    rwa [forwardConj_backwardConj hA hPQ hG_u hG_v hf hv_loc hτ η₁,
      forwardConj_backwardConj hA hPQ hG_u hG_v hf hv_loc hτ η₂] at h1
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hprop.continuous, hprop.isClosedMap, hbij⟩

/-- Homeomorphism property of `H(τ, ·)` for every `τ ≥ 0` under `(c1)`–`(c3)`. -/
theorem isHomeomorph_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsHomeomorph (forwardConj A P Q f τ) := by
  let hG_homeo := isHomeomorph_backwardConj hA hPQ hG_u hG_v hf hv_loc hτ
  let eG := hG_homeo.homeomorph (backwardConj A P Q f τ)
  have hH_eq : forwardConj A P Q f τ = eG.symm := by
    ext ξ i
    have h1 : forwardConj A P Q f τ ξ = eG.symm ξ := by
      calc forwardConj A P Q f τ ξ
          = forwardConj A P Q f τ (backwardConj A P Q f τ (eG.symm ξ)) := by
              rw [show backwardConj A P Q f τ (eG.symm ξ) = eG (eG.symm ξ) from rfl,
                eG.apply_symm_apply]
        _ = eG.symm ξ := forwardConj_backwardConj hA hPQ hG_u hG_v hf hv_loc hτ (eG.symm ξ)
    rw [h1]
  rw [hH_eq]
  exact eG.symm.isHomeomorph

/-- Continuity of `ξ ↦ H(τ, ξ)` for every `τ ≥ 0`. -/
theorem continuous_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (forwardConj A P Q f τ) :=
  (isHomeomorph_forwardConj hA hPQ hG_u hG_v hf hv_loc hτ).continuous

/-- Bundled homeomorphism `H(τ, ·) : ℝ^d ≃ₜ ℝ^d` for every `τ ≥ 0`. -/
noncomputable def forwardConjHomeomorph {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (isHomeomorph_forwardConj hA hPQ hG_u hG_v hf hv_loc hτ).homeomorph (forwardConj A P Q f τ)

@[simp]
lemma forwardConjHomeomorph_apply {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (ξ : EuclideanSpace ℝ (Fin d)) :
    forwardConjHomeomorph hA hPQ hG_u hG_v hf hv_loc hτ ξ = forwardConj A P Q f τ ξ := rfl

@[simp]
lemma forwardConjHomeomorph_symm_apply {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    (forwardConjHomeomorph hA hPQ hG_u hG_v hf hv_loc hτ).symm η =
      backwardConj A P Q f τ η := by
  apply (forwardConjHomeomorph hA hPQ hG_u hG_v hf hv_loc hτ).injective
  simp [forwardConj_backwardConj hA hPQ hG_u hG_v hf hv_loc hτ η]

end FixedPointsAndConjugacies

/-! ### 3. Main Theorem of Section 3: Topological Equivalence on `[0, ∞)` (`\label{167}`) -/

section MainTheorem

/-- The explicit conjugacy `forwardConj A P Q f` witnesses `[0, ∞)`-topological equivalence of
`x' = A(t) x` and `y' = A(t) y + f(t, y)` under `(c1)`–`(c3)` (and local integrability of `v`). -/
theorem isTopologicallyEquivalentWith_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b)) :
    IsTopologicallyEquivalentWith A f (Ici 0) (forwardConj A P Q f) := by
  refine ⟨fun x hx ↦ ?_, ⟨p, ?_⟩, fun τ hτ ↦
    isHomeomorph_forwardConj hA hPQ hG_u hG_v hf hv_loc hτ⟩
  · have hx_eq : EqOn x (linearSol A 0 (x 0)) (Ici 0) := fun t ht ↦
      eq_linearSol_of_isLinearSolOn hA hx le_rfl ht
    have hH_eq : EqOn (fun t ↦ forwardConj A P Q f t (x t))
        (quasilinearSol A f 0 (forwardConj A P Q f 0 (x 0))) (Ici 0) := fun t ht ↦ by
      dsimp only
      rw [hx_eq ht, forwardConj_linearSol hA hPQ hG_u hG_v hf hv_loc ht le_rfl (x 0)]
    have hsol := isQuasilinearSolOn_quasilinearSol_of_integrable hA hf hv_loc le_rfl
      (forwardConj A P Q f 0 (x 0))
    intro t ht
    have hd := (hsol t ht).congr hH_eq (hH_eq ht)
    simpa only [hH_eq ht] using hd
  · rintro _ ⟨⟨t, ξ⟩, ⟨ht, _⟩, rfl⟩
    simpa [forwardConj_def] using norm_auxW_le hA hPQ hG_u hG_v hf ht ξ

/-- **Main Topological Equivalence Theorem (`\label{167}`):** Under assumptions `(c1)`–`(c3)`
(with locally integrable Lipschitz weight `v`), the linear system `x' = A(t) x` and quasilinear
system `y' = A(t) y + f(t, y)` are `[0, ∞)`-topologically equivalent. -/
theorem isTopologicallyEquivalentOn_Ici_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ} {p q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b)) :
    IsTopologicallyEquivalentOn A f (Ici 0) :=
  ⟨forwardConj A P Q f,
    isTopologicallyEquivalentWith_forwardConj hA hPQ hG_u hG_v hf hv_loc⟩

/-- **Theorem 3.2 (`\label{167}`, under the standing conditions of Section 2):** If `A` is
continuous, nonsingular, and uniformly bounded (`IsUniformlyBoundedNonsingular A M`), `P, Q` are
invariant complementary projectors satisfying `(c2)` (`HasBoundedGreenIntegral`) and `(c3)`
(`HasContractiveGreenIntegral`), and `f` satisfies the standing perturbation condition
(`IsBoundedLipschitzPerturbation f u v`), then `x' = A(t) x` and `y' = A(t) y + f(t, y)` are
`[0, ∞)`-topologically equivalent. Local integrability of `v` on `[0, b]` is derived automatically
from `integrableOn_Icc_of_hasBoundedGreenIntegral`. -/
theorem isTopologicallyEquivalentOn_Ici_zero_of_bounded {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hG_u : HasBoundedGreenIntegral A P Q u p)
    (hG_v : HasContractiveGreenIntegral A P Q v q)
    (hf : IsBoundedLipschitzPerturbation f u v) :
    IsTopologicallyEquivalentOn A f (Ici 0) :=
  isTopologicallyEquivalentOn_Ici_zero hA.continuousOn hPQ hG_u hG_v hf fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hPQ (fun _ hs ↦ hf.nonneg_v hs)
      hG_v.hasBoundedGreenIntegral hb

end MainTheorem

end Papers.arxiv_2107_06745


