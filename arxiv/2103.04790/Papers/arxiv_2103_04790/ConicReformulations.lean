module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04790.Defs
public import Papers.arxiv_2103_04790.ConicHelpers
import PaperLib.Optimization.WassersteinDRO.ConcaveDuality
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Conic LMI Reformulations for Polyhedral and Ellipsoidal Uncertainty

Tractable linear matrix inequality (LMI) reformulations of the convex outer relaxation
`Z_C2_tilde` for quadratic-in-uncertainty constraints over polyhedral and ellipsoidal supports,
formalizing Propositions 2–4, Remark 6, and Appendix A of Yining Gu and Yanjun Wang,
*Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric*
(`arXiv:2103.04790`), building on the block-LMI, support, constraint, and ellipsoid S-lemma
infrastructure in `Papers.«arxiv-2103.04790».ConicHelpers`:

- Proposition 2 (`proposition2_polyhedral_LMI`): exact LMI reformulation `Z_C2_polyLMI` of
  `Z_C2_tilde` over a polyhedral support `{ξ | ∀ k, a k ⬝ᵥ ξ ≤ d k}` with `d k > 0` and
  `A t ≽ 0`.
- Proposition 3 (`proposition3_ellipsoidal_LMI`): exact LMI reformulation `Z_C2_ellipLMI` of
  `Z_C2_tilde` over an ellipsoidal support `{(ξ - ξ₀)ᵀ W⁻¹ (ξ - ξ₀) ≤ 1}` with `W ≻ 0` and
  `A t ≽ 0`.
- Proposition 4 (`proposition4_ellipsoidal_general_LMI`): unconditional exact LMI reformulation
  `Z_C2_ellipLMIGeneral` of `Z_C2_tilde` for `f_t(x, ξ) = w_t(ξ)ᵀ x` with quadratic `w_{tj}(ξ)`
  over an ellipsoid `W ≻ 0`, proved for all `x : Fin n → ℝ` via `ellipsoid_s_lemma`.
- Remark 6 (`Z_C2_polyLMI_convex`, `Z_C2_ellipLMI_convex`, `Z_C2_ellipLMIGeneral_convex`):
  convexity of the three LMI-representable feasible sets, together with a non-degenerate
  joint witness inhabiting Propositions 2–4.

## Main declarations

- `Papers.«arxiv-2103.04790».polyLMI`, `Papers.«arxiv-2103.04790».IsZC2PolyLMIFeasible`,
  `Papers.«arxiv-2103.04790».Z_C2_polyLMI`, `Papers.«arxiv-2103.04790».proposition2_polyhedral_LMI`
- `Papers.«arxiv-2103.04790».ellipLMI`, `Papers.«arxiv-2103.04790».IsZC2EllipLMIFeasible`,
  `Papers.«arxiv-2103.04790».Z_C2_ellipLMI`,
  `Papers.«arxiv-2103.04790».proposition3_ellipsoidal_LMI`
- `Papers.«arxiv-2103.04790».ellipLMIGeneral`,
  `Papers.«arxiv-2103.04790».IsZC2EllipLMIGeneralFeasible`,
  `Papers.«arxiv-2103.04790».Z_C2_ellipLMIGeneral`,
  `Papers.«arxiv-2103.04790».proposition4_ellipsoidal_general_LMI`
- `Papers.«arxiv-2103.04790».Z_C2_polyLMI_convex`, `Papers.«arxiv-2103.04790».Z_C2_ellipLMI_convex`,
  `Papers.«arxiv-2103.04790».Z_C2_ellipLMIGeneral_convex`,
  `Papers.«arxiv-2103.04790».conicReformulations_joint_witness`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`):
- Section 3 (Proposition 2, eqs. (25a)–(25d), lines 451–474) & Appendix A (lines 991–1035):
  `polyLMI`, `Z_C2_polyLMI`, `proposition2_polyhedral_LMI`.
- Section 3 (Proposition 3, eqs. (26a)–(26d), lines 475–497) & Appendix A (lines 1036–1088):
  `ellipLMI`, `Z_C2_ellipLMI`, `proposition3_ellipsoidal_LMI`.
- Section 3 (Proposition 4, eqs. (27a)–(27d), lines 498–520) & Appendix A (lines 1089–1140):
  `ellipLMIGeneral`, `Z_C2_ellipLMIGeneral`, `proposition4_ellipsoidal_general_LMI`.
- Section 3 (Remark 6, lines 521–522): `Z_C2_polyLMI_convex`, `Z_C2_ellipLMI_convex`,
  `Z_C2_ellipLMIGeneral_convex`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open Set Matrix
open scoped Matrix

/-! ### Polyhedral uncertainty support LMI reformulation (Proposition 2) -/

section Proposition2

variable {m l T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block LMI matrix `U(u, v, x, ν)` for the polyhedral uncertainty support reformulation. -/
def polyLMI (A : Matrix (Fin m) (Fin m) ℝ) (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (u : ℝ) (v x : Fin m → ℝ) (ν : Fin l → ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
  quadLMIBlock A (v - x - ∑ k : Fin l, ν k • a k) (u - ∑ k : Fin l, ν k * d k)

theorem polyLMI_def (A : Matrix (Fin m) (Fin m) ℝ) (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (u : ℝ) (v x : Fin m → ℝ) (ν : Fin l → ℝ) :
    polyLMI A a d u v x ν =
      quadLMIBlock A (v - x - ∑ k : Fin l, ν k • a k) (u - ∑ k : Fin l, ν k * d k) := by
  unfold polyLMI; rfl

/-- Feasibility predicate for the polyhedral LMI reformulation of `Z_C2_tilde`. -/
def IsZC2PolyLMIFeasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) (x : Fin m → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ)
    (u : Fin N → Fin T → ℝ) (ν : Fin N → Fin T → Fin l → ℝ) : Prop :=
  (∀ i : Fin N, ∀ t : Fin T,
    dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    u i t - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    (polyLMI (A t) a d (u i t) (v i t) x (ν i t)).PosSemidef) ∧
  (∀ t : Fin T, 0 < α t) ∧
  (∀ i : Fin N, ∀ t : Fin T, ∀ k : Fin l, 0 ≤ ν i t k) ∧
  (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t)

theorem isZC2PolyLMIFeasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) (x : Fin m → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ)
    (u : Fin N → Fin T → ℝ) (ν : Fin N → Fin T → Fin l → ℝ) :
    IsZC2PolyLMIFeasible e a d A b h ζ δ ε x v q α u ν ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        u i t - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        (polyLMI (A t) a d (u i t) (v i t) x (ν i t)).PosSemidef) ∧
      (∀ t : Fin T, 0 < α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, ∀ k : Fin l, 0 ≤ ν i t k) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) := by
  unfold IsZC2PolyLMIFeasible; exact Iff.rfl

@[simp]
theorem isZC2PolyLMIFeasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {a : Fin l → Fin m → ℝ}
    {d : Fin l → ℝ} {A : Fin T → Matrix (Fin m) (Fin m) ℝ} {b : Fin T → Fin m → ℝ}
    {h : Fin T → ℝ} {ζ : Fin N → (Fin m → ℝ)} {δ ε : ℝ} {x : Fin m → ℝ}
    {v : Fin N → Fin T → Fin m → ℝ} {q : Fin N → Fin T → ℝ} {α : Fin T → ℝ}
    {u : Fin N → Fin T → ℝ} {ν : Fin N → Fin T → Fin l → ℝ} :
    IsZC2PolyLMIFeasible e a d A b h ζ δ ε x v q α u ν ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        u i t - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        (polyLMI (A t) a d (u i t) (v i t) x (ν i t)).PosSemidef) ∧
      (∀ t : Fin T, 0 < α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, ∀ k : Fin l, 0 ≤ ν i t k) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) :=
  isZC2PolyLMIFeasible_def ..

/-- LMI-representable feasible set for `Z_C2_tilde` under polyhedral uncertainty support. -/
def Z_C2_polyLMI (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) : Set (Fin m → ℝ) :=
  {x | ∃ v q α u ν, IsZC2PolyLMIFeasible e a d A b h ζ δ ε x v q α u ν}

theorem Z_C2_polyLMI_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) :
    Z_C2_polyLMI e a d A b h ζ δ ε =
      {x | ∃ v q α u ν, IsZC2PolyLMIFeasible e a d A b h ζ δ ε x v q α u ν} := by
  unfold Z_C2_polyLMI; rfl

@[simp]
theorem mem_Z_C2_polyLMI_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {a : Fin l → Fin m → ℝ} {d : Fin l → ℝ}
    {A : Fin T → Matrix (Fin m) (Fin m) ℝ} {b : Fin T → Fin m → ℝ} {h : Fin T → ℝ}
    {ζ : Fin N → (Fin m → ℝ)} {δ ε : ℝ} {x : Fin m → ℝ} :
    x ∈ Z_C2_polyLMI e a d A b h ζ δ ε ↔
      ∃ v q α u ν, IsZC2PolyLMIFeasible e a d A b h ζ δ ε x v q α u ν := by
  rw [Z_C2_polyLMI_def, Set.mem_ofPred_eq]

private lemma polyLMI_posSemidef_iff {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A)
    (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ) (u : ℝ) (v x : Fin m → ℝ) (ν : Fin l → ℝ) :
    (polyLMI A a d u v x ν).PosSemidef ↔
      ∀ ξ : Fin m → ℝ,
        (v - x) ⬝ᵥ ξ - ξ ⬝ᵥ (A *ᵥ ξ) - ∑ k : Fin l, ν k * (a k ⬝ᵥ ξ - d k) ≤ u := by
  rw [polyLMI_def, quadLMIBlock_posSemidef_iff hA]
  refine forall_congr' fun ξ ↦ ?_
  have hsum : (∑ k : Fin l, ν k • a k) ⬝ᵥ ξ = ∑ k : Fin l, ν k * (a k ⬝ᵥ ξ) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
  have hsplit : ∑ k : Fin l, ν k * (a k ⬝ᵥ ξ - d k) =
      (∑ k : Fin l, ν k * (a k ⬝ᵥ ξ)) - ∑ k : Fin l, ν k * d k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [sub_dotProduct, hsum, hsplit]
  constructor <;> intro h <;> linarith

/-- Exact LMI reformulation of `Z_C2_tilde` for quadratic-in-uncertainty constraints over a
polyhedral support with strictly positive right-hand sides `d k > 0` and positive semidefinite
quadratic matrices `A t`. -/
theorem proposition2_polyhedral_LMI {a : Fin l → Fin m → ℝ} {d : Fin l → ℝ}
    (hd : ∀ k : Fin l, 0 < d k) {A : Fin T → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ t : Fin T, (A t).PosSemidef) (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) :
    Z_C2_tilde e (polyhedralSupport a d) ζ δ (quadConstraint A b h) ε =
      Z_C2_polyLMI e a d A b h ζ δ ε := by
  ext x
  simp only [mem_Z_C2_tilde_iff, isZC2TildeFeasible_iff, mem_Z_C2_polyLMI_iff,
    isZC2PolyLMIFeasible_iff]
  constructor
  · rintro ⟨v, q, α, hnorm, hG, hα, hq⟩
    have hdual : ∀ i : Fin N, ∀ t : Fin T,
        ∃ u_it : ℝ, ∃ ν_it : Fin l → ℝ,
          u_it - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t ∧
          (polyLMI (A t) a d u_it (v i t) x ν_it).PosSemidef ∧
          (∀ k : Fin l, 0 ≤ ν_it k) := by
      intro i t
      set M : ℝ := q i t + (b t ⬝ᵥ x + h t) - α t + v i t ⬝ᵥ ζ i
      let h₀ : (Fin m → ℝ) → ℝ := fun ξ ↦ (v i t - x) ⬝ᵥ ξ - ξ ⬝ᵥ (A t *ᵥ ξ)
      let g : Fin l → (Fin m → ℝ) → ℝ := fun k ξ ↦ a k ⬝ᵥ ξ - d k
      have hG_pt := (G_f_add_coe_le_zero_iff.mp (hG i t))
      have hM_ub : ∀ y ∈ h₀ '' {ξ ∈ Set.univ | ∀ k, g k ξ ≤ 0}, y ≤ M := by
        rintro _ ⟨ξ, ⟨_, hξg⟩, rfl⟩
        have hξmem : ξ ∈ polyhedralSupport a d := by
          rw [mem_polyhedralSupport_iff]
          intro k
          have := hξg k
          dsimp only [g] at this
          linarith
        have hpt := hG_pt ξ hξmem
        rw [quadConstraint_apply, trace_mul_vecMulVec_eq_dotProduct] at hpt
        have hcomm : ξ ⬝ᵥ x = x ⬝ᵥ ξ := dotProduct_comm ξ x
        dsimp only [h₀, M]
        rw [sub_dotProduct]
        linarith
      have hsl : ∃ ξ₀ ∈ (Set.univ : Set (Fin m → ℝ)), ∀ k : Fin l, g k ξ₀ < 0 := by
        refine ⟨0, Set.mem_univ 0, fun k ↦ ?_⟩
        dsimp only [g]
        rw [dotProduct_zero]
        linarith [hd k]
      have hne : (h₀ '' {ξ ∈ Set.univ | ∀ k, g k ξ ≤ 0}).Nonempty := by
        obtain ⟨ξ₀, hξ₀, hξ₀g⟩ := hsl
        exact ⟨h₀ ξ₀, ⟨ξ₀, ⟨hξ₀, fun k ↦ (hξ₀g k).le⟩, rfl⟩⟩
      obtain ⟨ν_it, hν_nn, hν_le⟩ :=
        Optimization.exists_lagrangeMultiplier_of_slater_sup
          convex_univ (concaveOn_linear_sub_quadForm (hA t) (v i t - x))
          (fun k ↦ convexOn_dotProduct_sub_const (a k) (d k)) hsl ⟨M, hM_ub⟩
      have hsup_le : sSup (h₀ '' {ξ ∈ Set.univ | ∀ k, g k ξ ≤ 0}) ≤ M := csSup_le hne hM_ub
      have hAsymm : (A t)ᵀ = A t := Matrix.isHermitian_iff_isSymm.mp (hA t).isHermitian
      refine ⟨M, ν_it, by dsimp only [M]; linarith, ?_, hν_nn⟩
      rw [polyLMI_posSemidef_iff hAsymm]
      intro ξ
      exact (hν_le ξ (Set.mem_univ ξ)).trans hsup_le
    choose u ν hu hpsd hν using hdual
    exact ⟨v, q, α, u, ν, hnorm, hu, hpsd, hα, hν, hq⟩
  · rintro ⟨v, q, α, u, ν, hnorm, hu, hpsd, hα, hν, hq⟩
    refine ⟨v, q, α, hnorm, fun i t ↦ ?_, hα, hq⟩
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    rw [mem_polyhedralSupport_iff] at hξ
    have hAsymm : (A t)ᵀ = A t := Matrix.isHermitian_iff_isSymm.mp (hA t).isHermitian
    have hLMI := (polyLMI_posSemidef_iff hAsymm a d (u i t) (v i t) x (ν i t)).mp (hpsd i t) ξ
    have hsum_nonpos : ∑ k : Fin l, ν i t k * (a k ⬝ᵥ ξ - d k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hν i t k) (by linarith [hξ k])
    have huit := hu i t
    rw [quadConstraint_apply, trace_mul_vecMulVec_eq_dotProduct]
    have hcomm : ξ ⬝ᵥ x = x ⬝ᵥ ξ := dotProduct_comm ξ x
    rw [sub_dotProduct] at hLMI
    linarith

end Proposition2

/-! ### Ellipsoidal uncertainty support LMI reformulation (Proposition 3) -/

section Proposition3

variable {m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block LMI matrix `U(u, v, x, ν)` for the ellipsoidal uncertainty support reformulation of
quadratic constraints with fixed quadratic matrix `A`. -/
def ellipLMI (W A : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ)
    (u : ℝ) (v x : Fin m → ℝ) (ν : ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
  quadLMIBlock (A + ν • W⁻¹) ((2 * ν) • (W⁻¹ *ᵥ ξ₀) + v - x)
    (u + ν * (ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ₀)) - ν)

theorem ellipLMI_def (W A : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ)
    (u : ℝ) (v x : Fin m → ℝ) (ν : ℝ) :
    ellipLMI W A ξ₀ u v x ν =
      quadLMIBlock (A + ν • W⁻¹) ((2 * ν) • (W⁻¹ *ᵥ ξ₀) + v - x)
        (u + ν * (ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ₀)) - ν) := by
  unfold ellipLMI; rfl

/-- Feasibility predicate for the ellipsoidal LMI reformulation of `Z_C2_tilde`. -/
def IsZC2EllipLMIFeasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) (x : Fin m → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ)
    (u : Fin N → Fin T → ℝ) (ν : Fin N → Fin T → ℝ) : Prop :=
  (∀ i : Fin N, ∀ t : Fin T,
    dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    u i t - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    (ellipLMI W (A t) ξ₀ (u i t) (v i t) x (ν i t)).PosSemidef) ∧
  (∀ t : Fin T, 0 < α t) ∧
  (∀ i : Fin N, ∀ t : Fin T, 0 ≤ ν i t) ∧
  (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t)

theorem isZC2EllipLMIFeasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) (x : Fin m → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ)
    (u : Fin N → Fin T → ℝ) (ν : Fin N → Fin T → ℝ) :
    IsZC2EllipLMIFeasible e W ξ₀ A b h ζ δ ε x v q α u ν ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        u i t - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        (ellipLMI W (A t) ξ₀ (u i t) (v i t) x (ν i t)).PosSemidef) ∧
      (∀ t : Fin T, 0 < α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ ν i t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) := by
  unfold IsZC2EllipLMIFeasible; exact Iff.rfl

@[simp]
theorem isZC2EllipLMIFeasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {W : Matrix (Fin m) (Fin m) ℝ}
    {ξ₀ : Fin m → ℝ} {A : Fin T → Matrix (Fin m) (Fin m) ℝ} {b : Fin T → Fin m → ℝ}
    {h : Fin T → ℝ} {ζ : Fin N → (Fin m → ℝ)} {δ ε : ℝ} {x : Fin m → ℝ}
    {v : Fin N → Fin T → Fin m → ℝ} {q : Fin N → Fin T → ℝ} {α : Fin T → ℝ}
    {u : Fin N → Fin T → ℝ} {ν : Fin N → Fin T → ℝ} :
    IsZC2EllipLMIFeasible e W ξ₀ A b h ζ δ ε x v q α u ν ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        u i t - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        (ellipLMI W (A t) ξ₀ (u i t) (v i t) x (ν i t)).PosSemidef) ∧
      (∀ t : Fin T, 0 < α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ ν i t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) :=
  isZC2EllipLMIFeasible_def ..

/-- LMI-representable feasible set for `Z_C2_tilde` under ellipsoidal uncertainty support. -/
def Z_C2_ellipLMI (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ)
    (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) : Set (Fin m → ℝ) :=
  {x | ∃ v q α u ν, IsZC2EllipLMIFeasible e W ξ₀ A b h ζ δ ε x v q α u ν}

theorem Z_C2_ellipLMI_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) :
    Z_C2_ellipLMI e W ξ₀ A b h ζ δ ε =
      {x | ∃ v q α u ν, IsZC2EllipLMIFeasible e W ξ₀ A b h ζ δ ε x v q α u ν} := by
  unfold Z_C2_ellipLMI; rfl

@[simp]
theorem mem_Z_C2_ellipLMI_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {W : Matrix (Fin m) (Fin m) ℝ}
    {ξ₀ : Fin m → ℝ} {A : Fin T → Matrix (Fin m) (Fin m) ℝ} {b : Fin T → Fin m → ℝ}
    {h : Fin T → ℝ} {ζ : Fin N → (Fin m → ℝ)} {δ ε : ℝ} {x : Fin m → ℝ} :
    x ∈ Z_C2_ellipLMI e W ξ₀ A b h ζ δ ε ↔
      ∃ v q α u ν, IsZC2EllipLMIFeasible e W ξ₀ A b h ζ δ ε x v q α u ν := by
  rw [Z_C2_ellipLMI_def, Set.mem_ofPred_eq]

/-- Exact LMI reformulation of `Z_C2_tilde` for quadratic-in-uncertainty constraints over an
ellipsoidal support with positive definite shape matrix `W` and positive semidefinite `A t`. -/
theorem proposition3_ellipsoidal_LMI {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (ξ₀ : Fin m → ℝ) {A : Fin T → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ t : Fin T, (A t).PosSemidef)
    (b : Fin T → Fin m → ℝ) (h : Fin T → ℝ) (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) :
    Z_C2_tilde e (ellipsoidalSupport W ξ₀) ζ δ (quadConstraint A b h) ε =
      Z_C2_ellipLMI e W ξ₀ A b h ζ δ ε := by
  have hWinv_pd : (W⁻¹).PosDef := hW.inv
  have hWinv_psd : (W⁻¹).PosSemidef := hWinv_pd.posSemidef
  have hWinv_symm : (W⁻¹)ᵀ = W⁻¹ := Matrix.isHermitian_iff_isSymm.mp hWinv_psd.isHermitian
  ext x
  simp only [mem_Z_C2_tilde_iff, isZC2TildeFeasible_iff, mem_Z_C2_ellipLMI_iff,
    isZC2EllipLMIFeasible_iff]
  constructor
  · rintro ⟨v, q, α, hnorm, hG, hα, hq⟩
    have hdual : ∀ i : Fin N, ∀ t : Fin T,
        ∃ u_it ν_it : ℝ,
          u_it - (b t ⬝ᵥ x + h t) + α t - v i t ⬝ᵥ ζ i ≤ q i t ∧
          (ellipLMI W (A t) ξ₀ u_it (v i t) x ν_it).PosSemidef ∧
          0 ≤ ν_it := by
      intro i t
      set M : ℝ := q i t + (b t ⬝ᵥ x + h t) - α t + v i t ⬝ᵥ ζ i
      let h₀ : (Fin m → ℝ) → ℝ := fun ξ ↦ (v i t - x) ⬝ᵥ ξ - ξ ⬝ᵥ (A t *ᵥ ξ)
      let g : (Fin m → ℝ) → ℝ := fun ξ ↦ (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) - 1
      have hG_pt := G_f_add_coe_le_zero_iff.mp (hG i t)
      have hM : ∀ ξ ∈ (Set.univ : Set (Fin m → ℝ)), g ξ ≤ 0 → h₀ ξ ≤ M := by
        intro ξ _ hξg
        have hξmem : ξ ∈ ellipsoidalSupport W ξ₀ := by
          rw [mem_ellipsoidalSupport_iff]
          dsimp only [g] at hξg
          linarith
        have hpt := hG_pt ξ hξmem
        rw [quadConstraint_apply, trace_mul_vecMulVec_eq_dotProduct] at hpt
        have hcomm : ξ ⬝ᵥ x = x ⬝ᵥ ξ := dotProduct_comm ξ x
        dsimp only [h₀, M]
        rw [sub_dotProduct]
        linarith
      have hsl : ∃ ξ' ∈ (Set.univ : Set (Fin m → ℝ)), g ξ' < 0 := by
        refine ⟨ξ₀, Set.mem_univ ξ₀, ?_⟩
        dsimp only [g]
        simp
      obtain ⟨ν_it, hν_nn, hν_le⟩ :=
        Optimization.exists_lagrangeMultiplier_single_sup
          convex_univ (concaveOn_linear_sub_quadForm (hA t) (v i t - x))
          (convexOn_shifted_quadForm_of_posSemidef hWinv_psd ξ₀) hsl hM
      have hAsymm : (A t)ᵀ = A t := Matrix.isHermitian_iff_isSymm.mp (hA t).isHermitian
      refine ⟨M, ν_it, by dsimp only [M]; linarith, ?_, hν_nn⟩
      rw [ellipLMI_def]
      have hp : (2 * ν_it) • (W⁻¹ *ᵥ ξ₀) + v i t - x = (2 * ν_it) • (W⁻¹ *ᵥ ξ₀) + (v i t - x) :=
        add_sub_assoc _ _ _
      rw [hp, quadLMIBlock_ellip_posSemidef_iff hWinv_symm hAsymm]
      intro ξ
      exact hν_le ξ (Set.mem_univ ξ)
    choose u ν hu hpsd hν using hdual
    exact ⟨v, q, α, u, ν, hnorm, hu, hpsd, hα, hν, hq⟩
  · rintro ⟨v, q, α, u, ν, hnorm, hu, hpsd, hα, hν, hq⟩
    refine ⟨v, q, α, hnorm, fun i t ↦ ?_, hα, hq⟩
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    rw [mem_ellipsoidalSupport_iff] at hξ
    have hAsymm : (A t)ᵀ = A t := Matrix.isHermitian_iff_isSymm.mp (hA t).isHermitian
    have hLMI := hpsd i t
    rw [ellipLMI_def, add_sub_assoc, quadLMIBlock_ellip_posSemidef_iff hWinv_symm hAsymm] at hLMI
    have hpt := hLMI ξ
    have hpen : ν i t * ((ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hν i t) (by linarith)
    have huit := hu i t
    rw [quadConstraint_apply, trace_mul_vecMulVec_eq_dotProduct]
    have hcomm : ξ ⬝ᵥ x = x ⬝ᵥ ξ := dotProduct_comm ξ x
    rw [sub_dotProduct] at hpt
    linarith

end Proposition3

/-! ### General ellipsoidal quadratic-in-uncertainty LMI reformulation (Proposition 4) -/

section Proposition4

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block LMI matrix `U(u, v, x, ν)` for the general ellipsoidal reformulation. -/
def ellipLMIGeneral (W : Matrix (Fin m) (Fin m) ℝ)
    (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (ξ₀ : Fin m → ℝ)
    (t : Fin T) (u : ℝ) (v : Fin m → ℝ) (x : Fin n → ℝ) (ν : ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
  quadLMIBlock (quadWeightMat W_mat t x + ν • W⁻¹)
    ((2 * ν) • (W⁻¹ *ᵥ ξ₀) + v - quadWeightVec r t x)
    (u + ν * (ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ₀)) - ν)

theorem ellipLMIGeneral_def (W : Matrix (Fin m) (Fin m) ℝ)
    (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (ξ₀ : Fin m → ℝ)
    (t : Fin T) (u : ℝ) (v : Fin m → ℝ) (x : Fin n → ℝ) (ν : ℝ) :
    ellipLMIGeneral W W_mat r ξ₀ t u v x ν =
      quadLMIBlock (quadWeightMat W_mat t x + ν • W⁻¹)
        ((2 * ν) • (W⁻¹ *ᵥ ξ₀) + v - quadWeightVec r t x)
        (u + ν * (ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ₀)) - ν) := by
  unfold ellipLMIGeneral; rfl

/-- Feasibility predicate for the general ellipsoidal LMI reformulation of `Z_C2_tilde`. -/
def IsZC2EllipLMIGeneralFeasible (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (W : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ)
    (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) (x : Fin n → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ)
    (u : Fin N → Fin T → ℝ) (ν : Fin N → Fin T → ℝ) : Prop :=
  (∀ i : Fin N, ∀ t : Fin T,
    dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    u i t - quadWeightConst h t x + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
  (∀ i : Fin N, ∀ t : Fin T,
    (ellipLMIGeneral W W_mat r ξ₀ t (u i t) (v i t) x (ν i t)).PosSemidef) ∧
  (∀ t : Fin T, 0 < α t) ∧
  (∀ i : Fin N, ∀ t : Fin T, 0 ≤ ν i t) ∧
  (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t)

theorem isZC2EllipLMIGeneralFeasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (W : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ)
    (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) (x : Fin n → ℝ)
    (v : Fin N → Fin T → Fin m → ℝ) (q : Fin N → Fin T → ℝ) (α : Fin T → ℝ)
    (u : Fin N → Fin T → ℝ) (ν : Fin N → Fin T → ℝ) :
    IsZC2EllipLMIGeneralFeasible e W ξ₀ W_mat r h ζ δ ε x v q α u ν ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        u i t - quadWeightConst h t x + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        (ellipLMIGeneral W W_mat r ξ₀ t (u i t) (v i t) x (ν i t)).PosSemidef) ∧
      (∀ t : Fin T, 0 < α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ ν i t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) := by
  unfold IsZC2EllipLMIGeneralFeasible; exact Iff.rfl

@[simp]
theorem isZC2EllipLMIGeneralFeasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)}
    {W : Matrix (Fin m) (Fin m) ℝ} {ξ₀ : Fin m → ℝ}
    {W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ}
    {r : Fin T → Fin n → Fin m → ℝ} {h : Fin T → Fin n → ℝ}
    {ζ : Fin N → (Fin m → ℝ)} {δ ε : ℝ} {x : Fin n → ℝ}
    {v : Fin N → Fin T → Fin m → ℝ} {q : Fin N → Fin T → ℝ} {α : Fin T → ℝ}
    {u : Fin N → Fin T → ℝ} {ν : Fin N → Fin T → ℝ} :
    IsZC2EllipLMIGeneralFeasible e W ξ₀ W_mat r h ζ δ ε x v q α u ν ↔
      (∀ i : Fin N, ∀ t : Fin T,
        dualNorm e (v i t) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q j t ≤ ε * α t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        u i t - quadWeightConst h t x + α t - v i t ⬝ᵥ ζ i ≤ q i t) ∧
      (∀ i : Fin N, ∀ t : Fin T,
        (ellipLMIGeneral W W_mat r ξ₀ t (u i t) (v i t) x (ν i t)).PosSemidef) ∧
      (∀ t : Fin T, 0 < α t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ ν i t) ∧
      (∀ i : Fin N, ∀ t : Fin T, 0 ≤ q i t) :=
  isZC2EllipLMIGeneralFeasible_def ..

/-- LMI-representable feasible set for `Z_C2_tilde` under general quadratic-in-uncertainty,
linear-in-decision constraints over an ellipsoidal support. -/
def Z_C2_ellipLMIGeneral (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ v q α u ν, IsZC2EllipLMIGeneralFeasible e W ξ₀ W_mat r h ζ δ ε x v q α u ν}

theorem Z_C2_ellipLMIGeneral_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) :
    Z_C2_ellipLMIGeneral e W ξ₀ W_mat r h ζ δ ε =
      {x | ∃ v q α u ν, IsZC2EllipLMIGeneralFeasible e W ξ₀ W_mat r h ζ δ ε x v q α u ν} := by
  unfold Z_C2_ellipLMIGeneral; rfl

@[simp]
theorem mem_Z_C2_ellipLMIGeneral_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)}
    {W : Matrix (Fin m) (Fin m) ℝ} {ξ₀ : Fin m → ℝ}
    {W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ}
    {r : Fin T → Fin n → Fin m → ℝ} {h : Fin T → Fin n → ℝ}
    {ζ : Fin N → (Fin m → ℝ)} {δ ε : ℝ} {x : Fin n → ℝ} :
    x ∈ Z_C2_ellipLMIGeneral e W ξ₀ W_mat r h ζ δ ε ↔
      ∃ v q α u ν, IsZC2EllipLMIGeneralFeasible e W ξ₀ W_mat r h ζ δ ε x v q α u ν := by
  rw [Z_C2_ellipLMIGeneral_def, Set.mem_ofPred_eq]

/-- Unconditional exact LMI reformulation of `Z_C2_tilde` for general quadratic-in-uncertainty,
linear-in-decision constraints `f_t(x, ξ) = w_t(ξ)ᵀ x` over an ellipsoidal support with positive
definite shape matrix `W` and positive semidefinite component matrices `W_{tj}`, valid for all
`x : Fin n → ℝ`. -/
theorem proposition4_ellipsoidal_general_LMI {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (ξ₀ : Fin m → ℝ) {W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ}
    (hWmat : ∀ t : Fin T, ∀ j : Fin n, (W_mat t j).PosSemidef)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ ε : ℝ) :
    Z_C2_tilde e (ellipsoidalSupport W ξ₀) ζ δ (quadWeightedConstraint W_mat r h) ε =
      Z_C2_ellipLMIGeneral e W ξ₀ W_mat r h ζ δ ε := by
  have hWinv_pd : (W⁻¹).PosDef := hW.inv
  have hWinv_symm : (W⁻¹)ᵀ = W⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp hWinv_pd.posSemidef.isHermitian
  have hWtx_symm : ∀ (t : Fin T) (x : Fin n → ℝ),
      (quadWeightMat W_mat t x)ᵀ = quadWeightMat W_mat t x := by
    intro t x
    rw [quadWeightMat_def, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.isHermitian_iff_isSymm.mp (hWmat t j).isHermitian]
  ext x
  simp only [mem_Z_C2_tilde_iff, isZC2TildeFeasible_iff, mem_Z_C2_ellipLMIGeneral_iff,
    isZC2EllipLMIGeneralFeasible_iff]
  constructor
  · rintro ⟨v, q, α, hnorm, hG, hα, hq⟩
    have hdual : ∀ i : Fin N, ∀ t : Fin T,
        ∃ u_it ν_it : ℝ,
          u_it - quadWeightConst h t x + α t - v i t ⬝ᵥ ζ i ≤ q i t ∧
          (ellipLMIGeneral W W_mat r ξ₀ t u_it (v i t) x ν_it).PosSemidef ∧
          0 ≤ ν_it := by
      intro i t
      set M : ℝ := q i t + quadWeightConst h t x - α t + v i t ⬝ᵥ ζ i
      have hG_pt := G_f_add_coe_le_zero_iff.mp (hG i t)
      have hbound : ∀ ξ ∈ ellipsoidalSupport W ξ₀,
          (v i t - quadWeightVec r t x) ⬝ᵥ ξ - ξ ⬝ᵥ (quadWeightMat W_mat t x *ᵥ ξ) ≤ M := by
        intro ξ hξ
        have hpt := hG_pt ξ hξ
        rw [quadWeightedConstraint_eq] at hpt
        rw [sub_dotProduct]
        dsimp only [M]
        linarith
      obtain ⟨ν_it, hν_nn, hν_le⟩ :=
        (ellipsoid_s_lemma hW (hWtx_symm t x) ξ₀ (v i t - quadWeightVec r t x) M).mp hbound
      refine ⟨M, ν_it, by dsimp only [M]; linarith, ?_, hν_nn⟩
      rw [ellipLMIGeneral_def, add_sub_assoc,
        quadLMIBlock_ellip_posSemidef_iff hWinv_symm (hWtx_symm t x)]
      exact hν_le
    choose u ν hu hpsd hν using hdual
    exact ⟨v, q, α, u, ν, hnorm, hu, hpsd, hα, hν, hq⟩
  · rintro ⟨v, q, α, u, ν, hnorm, hu, hpsd, hα, hν, hq⟩
    refine ⟨v, q, α, hnorm, fun i t ↦ ?_, hα, hq⟩
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    rw [mem_ellipsoidalSupport_iff] at hξ
    have hLMI := hpsd i t
    rw [ellipLMIGeneral_def, add_sub_assoc,
      quadLMIBlock_ellip_posSemidef_iff hWinv_symm (hWtx_symm t x)] at hLMI
    have hpt := hLMI ξ
    have hpen : ν i t * ((ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hν i t) (by linarith)
    have huit := hu i t
    rw [quadWeightedConstraint_eq]
    rw [sub_dotProduct] at hpt
    linarith

end Proposition4

/-! ### Convexity of the LMI feasible sets (Remark 6) and non-degenerate witness -/

section Remark6AndWitness

variable {n m l T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dualNorm_convex_comb_le (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (v₁ v₂ : Fin m → ℝ) :
    dualNorm e (a • v₁ + b • v₂) ≤ a * dualNorm e v₁ + b * dualNorm e v₂ := by
  calc
    dualNorm e (a • v₁ + b • v₂) ≤ dualNorm e (a • v₁) + dualNorm e (b • v₂) :=
      dualNorm_add_le e _ _
    _ = |a| * dualNorm e v₁ + |b| * dualNorm e v₂ := by
      rw [dualNorm_smul, dualNorm_smul]
    _ = a * dualNorm e v₁ + b * dualNorm e v₂ := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

private lemma convex_comb_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) :
    0 < a * x + b * y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

private lemma dualNorm_budget_convex_comb (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {δ ε a b : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) {v₁ v₂ : Fin m → ℝ} {q₁ q₂ : Fin N → ℝ}
    {α₁ α₂ : ℝ}
    (h1 : dualNorm e v₁ * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q₁ j ≤ ε * α₁)
    (h2 : dualNorm e v₂ * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, q₂ j ≤ ε * α₂) :
    dualNorm e (a • v₁ + b • v₂) * δ + (N : ℝ)⁻¹ * ∑ j : Fin N, (a * q₁ j + b * q₂ j) ≤
      ε * (a * α₁ + b * α₂) := by
  have hdn := mul_le_mul_of_nonneg_right (dualNorm_convex_comb_le e ha hb v₁ v₂) hδ
  have hsum : ∑ j : Fin N, (a * q₁ j + b * q₂ j) =
      a * ∑ j : Fin N, q₁ j + b * ∑ j : Fin N, q₂ j := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  linarith

/-- Convexity of the polyhedral LMI feasible set `Z_C2_polyLMI` for nonnegative Wasserstein radius
`δ ≥ 0`. -/
theorem Z_C2_polyLMI_convex (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (a_vec : Fin l → Fin m → ℝ) (d : Fin l → ℝ)
    (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b_vec : Fin T → Fin m → ℝ) (h : Fin T → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ) :
    Convex ℝ (Z_C2_polyLMI e a_vec d A b_vec h ζ δ ε) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_Z_C2_polyLMI_iff] at hx₁ hx₂ ⊢
  obtain ⟨v₁, q₁, α₁, u₁, ν₁, hnorm₁, hu₁, hpsd₁, hα₁, hν₁, hq₁⟩ := hx₁
  obtain ⟨v₂, q₂, α₂, u₂, ν₂, hnorm₂, hu₂, hpsd₂, hα₂, hν₂, hq₂⟩ := hx₂
  refine ⟨fun i t ↦ a • v₁ i t + b • v₂ i t, fun i t ↦ a * q₁ i t + b * q₂ i t,
    fun t ↦ a * α₁ t + b * α₂ t, fun i t ↦ a * u₁ i t + b * u₂ i t,
    fun i t k ↦ a * ν₁ i t k + b * ν₂ i t k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    exact dualNorm_budget_convex_comb e hδ ha hb (hnorm₁ i t) (hnorm₂ i t)
  · intro i t
    have h1 := mul_le_mul_of_nonneg_left (hu₁ i t) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂ i t) hb
    simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hconst : h t = a * h t + b * h t := by rw [hb_eq]; ring
    linarith
  · intro i t
    have hmat : polyLMI (A t) a_vec d (a * u₁ i t + b * u₂ i t)
        (a • v₁ i t + b • v₂ i t) (a • x₁ + b • x₂) (fun k ↦ a * ν₁ i t k + b * ν₂ i t k) =
        a • polyLMI (A t) a_vec d (u₁ i t) (v₁ i t) x₁ (ν₁ i t) +
          b • polyLMI (A t) a_vec d (u₂ i t) (v₂ i t) x₂ (ν₂ i t) := by
      rw [polyLMI_def, polyLMI_def, polyLMI_def, ← quadLMIBlock_smul, ← quadLMIBlock_smul,
        ← quadLMIBlock_add]
      congr 1
      · rw [← add_smul, hab, one_smul]
      · ext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have hsum : ∑ k : Fin l, (a * ν₁ i t k + b * ν₂ i t k) * a_vec k r =
            a * ∑ k : Fin l, ν₁ i t k * a_vec k r + b * ∑ k : Fin l, ν₂ i t k * a_vec k r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsum]
        ring
      · have hsum : ∑ k : Fin l, (a * ν₁ i t k + b * ν₂ i t k) * d k =
            a * ∑ k : Fin l, ν₁ i t k * d k + b * ∑ k : Fin l, ν₂ i t k * d k := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsum]
        ring
    rw [hmat]
    exact ((hpsd₁ i t).smul ha).add ((hpsd₂ i t).smul hb)
  · intro t
    exact convex_comb_pos ha hb hab (hα₁ t) (hα₂ t)
  · intro i t k
    exact add_nonneg (mul_nonneg ha (hν₁ i t k)) (mul_nonneg hb (hν₂ i t k))
  · intro i t
    exact add_nonneg (mul_nonneg ha (hq₁ i t)) (mul_nonneg hb (hq₂ i t))

/-- Convexity of the ellipsoidal LMI feasible set `Z_C2_ellipLMI` for nonnegative Wasserstein
radius `δ ≥ 0`. -/
theorem Z_C2_ellipLMI_convex (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b_vec : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ) :
    Convex ℝ (Z_C2_ellipLMI e W ξ₀ A b_vec h ζ δ ε) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_Z_C2_ellipLMI_iff] at hx₁ hx₂ ⊢
  obtain ⟨v₁, q₁, α₁, u₁, ν₁, hnorm₁, hu₁, hpsd₁, hα₁, hν₁, hq₁⟩ := hx₁
  obtain ⟨v₂, q₂, α₂, u₂, ν₂, hnorm₂, hu₂, hpsd₂, hα₂, hν₂, hq₂⟩ := hx₂
  refine ⟨fun i t ↦ a • v₁ i t + b • v₂ i t, fun i t ↦ a * q₁ i t + b * q₂ i t,
    fun t ↦ a * α₁ t + b * α₂ t, fun i t ↦ a * u₁ i t + b * u₂ i t,
    fun i t ↦ a * ν₁ i t + b * ν₂ i t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    exact dualNorm_budget_convex_comb e hδ ha hb (hnorm₁ i t) (hnorm₂ i t)
  · intro i t
    have h1 := mul_le_mul_of_nonneg_left (hu₁ i t) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂ i t) hb
    simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hconst : h t = a * h t + b * h t := by rw [hb_eq]; ring
    linarith
  · intro i t
    have hmat : ellipLMI W (A t) ξ₀ (a * u₁ i t + b * u₂ i t)
        (a • v₁ i t + b • v₂ i t) (a • x₁ + b • x₂) (a * ν₁ i t + b * ν₂ i t) =
        a • ellipLMI W (A t) ξ₀ (u₁ i t) (v₁ i t) x₁ (ν₁ i t) +
          b • ellipLMI W (A t) ξ₀ (u₂ i t) (v₂ i t) x₂ (ν₂ i t) := by
      rw [ellipLMI_def, ellipLMI_def, ellipLMI_def, ← quadLMIBlock_smul, ← quadLMIBlock_smul,
        ← quadLMIBlock_add]
      congr 1
      · ext r c
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]; ring
      · ext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · ring
    rw [hmat]
    exact ((hpsd₁ i t).smul ha).add ((hpsd₂ i t).smul hb)
  · intro t
    exact convex_comb_pos ha hb hab (hα₁ t) (hα₂ t)
  · intro i t
    exact add_nonneg (mul_nonneg ha (hν₁ i t)) (mul_nonneg hb (hν₂ i t))
  · intro i t
    exact add_nonneg (mul_nonneg ha (hq₁ i t)) (mul_nonneg hb (hq₂ i t))

/-- Convexity of the general ellipsoidal LMI feasible set `Z_C2_ellipLMIGeneral` for nonnegative
Wasserstein radius `δ ≥ 0`. -/
theorem Z_C2_ellipLMIGeneral_convex (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (W : Matrix (Fin m) (Fin m) ℝ)
    (ξ₀ : Fin m → ℝ) (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r_vec : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ) :
    Convex ℝ (Z_C2_ellipLMIGeneral e W ξ₀ W_mat r_vec h ζ δ ε) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_Z_C2_ellipLMIGeneral_iff] at hx₁ hx₂ ⊢
  obtain ⟨v₁, q₁, α₁, u₁, ν₁, hnorm₁, hu₁, hpsd₁, hα₁, hν₁, hq₁⟩ := hx₁
  obtain ⟨v₂, q₂, α₂, u₂, ν₂, hnorm₂, hu₂, hpsd₂, hα₂, hν₂, hq₂⟩ := hx₂
  refine ⟨fun i t ↦ a • v₁ i t + b • v₂ i t, fun i t ↦ a * q₁ i t + b * q₂ i t,
    fun t ↦ a * α₁ t + b * α₂ t, fun i t ↦ a * u₁ i t + b * u₂ i t,
    fun i t ↦ a * ν₁ i t + b * ν₂ i t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    exact dualNorm_budget_convex_comb e hδ ha hb (hnorm₁ i t) (hnorm₂ i t)
  · intro i t
    have h1 := mul_le_mul_of_nonneg_left (hu₁ i t) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂ i t) hb
    have hH : quadWeightConst h t (a • x₁ + b • x₂) =
        a * quadWeightConst h t x₁ + b * quadWeightConst h t x₂ := by
      simp only [quadWeightConst_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hH, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith
  · intro i t
    have hmat : ellipLMIGeneral W W_mat r_vec ξ₀ t (a * u₁ i t + b * u₂ i t)
        (a • v₁ i t + b • v₂ i t) (a • x₁ + b • x₂) (a * ν₁ i t + b * ν₂ i t) =
        a • ellipLMIGeneral W W_mat r_vec ξ₀ t (u₁ i t) (v₁ i t) x₁ (ν₁ i t) +
          b • ellipLMIGeneral W W_mat r_vec ξ₀ t (u₂ i t) (v₂ i t) x₂ (ν₂ i t) := by
      rw [ellipLMIGeneral_def, ellipLMIGeneral_def, ellipLMIGeneral_def, ← quadLMIBlock_smul,
        ← quadLMIBlock_smul, ← quadLMIBlock_add]
      congr 1
      · ext r c
        simp only [quadWeightMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ j : Fin n, (a * x₁ j + b * x₂ j) * W_mat t j r c =
            a * ∑ j : Fin n, x₁ j * W_mat t j r c + b * ∑ j : Fin n, x₂ j * W_mat t j r c := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum]
        ring
      · ext r
        simp only [quadWeightVec_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul]
        have hsum : ∑ j : Fin n, (a * x₁ j + b * x₂ j) * r_vec t j r =
            a * ∑ j : Fin n, x₁ j * r_vec t j r + b * ∑ j : Fin n, x₂ j * r_vec t j r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum]
        ring
      · ring
    rw [hmat]
    exact ((hpsd₁ i t).smul ha).add ((hpsd₂ i t).smul hb)
  · intro t
    exact convex_comb_pos ha hb hab (hα₁ t) (hα₂ t)
  · intro i t
    exact add_nonneg (mul_nonneg ha (hν₁ i t)) (mul_nonneg hb (hν₂ i t))
  · intro i t
    exact add_nonneg (mul_nonneg ha (hq₁ i t)) (mul_nonneg hb (hq₂ i t))

/-- Non-degenerate two-dimensional (`m = n = T = N = l = 2`) joint witness inhabiting all
hypotheses and conclusions of the polyhedral, ellipsoidal, and general ellipsoidal LMI
reformulations simultaneously, with anisotropic ellipsoid `W = diag(2, 3)`, nonzero center
`ξ₀ = (1, -1)`, distinct PSD matrices `A₀ ≠ A₁`, and feasible decision `x = (1, 2)`. -/
theorem conicReformulations_joint_witness :
    let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.refl ℝ (Fin 2 → ℝ)
    let a : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let d : Fin 2 → ℝ := ![1, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let ξ₀ : Fin 2 → ℝ := ![1, -1]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, 2], Matrix.diagonal ![2, 1]]
    let b : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let h : Fin 2 → ℝ := ![5, 5]
    let W_mat : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t _ ↦ A t
    let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ ![1, 0]
    let h4 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 5
    let ζ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1 / 2, -1 / 2]]
    let δ : ℝ := 1 / 10
    let ε : ℝ := 1 / 4
    let x : Fin 2 → ℝ := ![1, 2]
    (∀ k : Fin 2, 0 < d k) ∧
    W.PosDef ∧
    (∀ t : Fin 2, (A t).PosSemidef) ∧
    (∀ t j : Fin 2, (W_mat t j).PosSemidef) ∧
    x ∈ Z_C2_polyLMI e a d A b h ζ δ ε ∧
    x ∈ Z_C2_ellipLMI e W ξ₀ A b h ζ δ ε ∧
    x ∈ Z_C2_ellipLMIGeneral e W ξ₀ W_mat r h4 ζ δ ε ∧
    Convex ℝ (Z_C2_polyLMI e a d A b h ζ δ ε) ∧
    Convex ℝ (Z_C2_ellipLMI e W ξ₀ A b h ζ δ ε) ∧
    Convex ℝ (Z_C2_ellipLMIGeneral e W ξ₀ W_mat r h4 ζ δ ε) := by
  intro e a d W ξ₀ A b h W_mat r h4 ζ δ ε x
  have hd : ∀ k : Fin 2, 0 < d k := by
    intro k; fin_cases k <;> norm_num [d]
  have hW : W.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro k; fin_cases k <;> norm_num
  have hA : ∀ t : Fin 2, (A t).PosSemidef := by
    intro t
    fin_cases t <;>
      simp [A, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  have hWmat : ∀ t j : Fin 2, (W_mat t j).PosSemidef := fun t _ ↦ hA t
  have hδ : 0 ≤ δ := by norm_num [δ]
  have hx_quad : ∀ (Ξ : Set (Fin 2 → ℝ)),
      x ∈ Z_C2_tilde e Ξ ζ δ (quadConstraint A b h) ε := by
    intro Ξ
    simp only [mem_Z_C2_tilde_iff, isZC2TildeFeasible_iff]
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, ?_, ?_, fun _ ↦ zero_lt_one, fun _ _ ↦ le_rfl⟩
    · intro i t
      simp [ε]
    · intro i t
      rw [G_f_add_coe_le_zero_iff]
      intro ξ _
      rw [quadConstraint_apply, trace_mul_vecMulVec_eq_dotProduct]
      fin_cases t
      · simp only [A, b, h, x, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Pi.zero_apply, zero_mul,
          add_zero, sub_zero]
        nlinarith [sq_nonneg (ξ 0 + 1 / 2), sq_nonneg (ξ 1 + 1 / 2)]
      · simp only [A, b, h, x, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Pi.zero_apply, zero_mul,
          add_zero, sub_zero]
        nlinarith [sq_nonneg (ξ 0 + 1 / 4), sq_nonneg (ξ 1 + 1)]
  have hx_poly : x ∈ Z_C2_polyLMI e a d A b h ζ δ ε := by
    rw [← proposition2_polyhedral_LMI hd hA b h e ζ δ ε]
    exact hx_quad _
  have hx_ellip : x ∈ Z_C2_ellipLMI e W ξ₀ A b h ζ δ ε := by
    rw [← proposition3_ellipsoidal_LMI hW ξ₀ hA b h e ζ δ ε]
    exact hx_quad _
  have hx_gen : x ∈ Z_C2_ellipLMIGeneral e W ξ₀ W_mat r h4 ζ δ ε := by
    rw [← proposition4_ellipsoidal_general_LMI hW ξ₀ hWmat r h4 e ζ δ ε]
    simp only [mem_Z_C2_tilde_iff, isZC2TildeFeasible_iff]
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, ?_, ?_, fun _ ↦ zero_lt_one, fun _ _ ↦ le_rfl⟩
    · intro i t
      simp [ε]
    · intro i t
      rw [G_f_add_coe_le_zero_iff]
      intro ξ _
      rw [quadWeightedConstraint_apply]
      fin_cases t
      · simp only [W_mat, A, r, h4, x, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Pi.zero_apply, zero_mul,
          add_zero, sub_zero]
        nlinarith [sq_nonneg (ξ 0 + 1 / 2), sq_nonneg (ξ 1)]
      · simp only [W_mat, A, r, h4, x, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Pi.zero_apply, zero_mul,
          add_zero, sub_zero]
        nlinarith [sq_nonneg (ξ 0 + 1 / 4), sq_nonneg (ξ 1)]
  exact ⟨hd, hW, hA, hWmat, hx_poly, hx_ellip, hx_gen,
    Z_C2_polyLMI_convex e a d A b h ζ hδ ε,
    Z_C2_ellipLMI_convex e W ξ₀ A b h ζ hδ ε,
    Z_C2_ellipLMIGeneral_convex e W ξ₀ W_mat r h4 ζ hδ ε⟩

end Remark6AndWitness

end Papers.arxiv_2103_04790
