module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08323.Operators

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Isometric Weighted Composition Operators Between Weighted Hardy Spaces

This module formalizes the characterization and nonexistence results for isometric weighted
composition operators $W_{\psi,\varphi}$ between discrete weighted Hardy spaces
$\mathbb{T}_{\sigma,p}$ on locally finite rooted trees from Section 6 of P. Muthukumar,
Ajay K. Sharma, and Vivek Kumar, *Weighted composition operators between weighted Hardy spaces on
rooted trees* (`arXiv:2112.08323v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_08323.bddAbove_iso_fiber_top_top`,
  `Papers.arxiv_2112_08323.isNormPreserving_weightedComp_top_top_iff`,
  `Papers.arxiv_2112_08323.isometry_weightedComp_top_top_iff`,
  `Papers.arxiv_2112_08323.exists_isometry_weightedComp_top_top_iff`: characterization of
  isometric weighted composition operators
  $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$ in terms of
  surjectivity of $\varphi$ and unit fiberwise suprema
  $\sup_{x \in \varphi^{-1}(y)} \frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(\varphi(x))} = 1$.
* `Papers.arxiv_2112_08323.not_isNormPreserving_weightedComp_to_top_of_two_le_levelCard`,
  `Papers.arxiv_2112_08323.not_isNormPreserving_weightedComp_to_top`,
  `Papers.arxiv_2112_08323.not_isometry_weightedComp_to_top`: nonexistence of norm-preserving
  or isometric weighted composition operators
  $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ for
  $0 < p < \infty$ whenever some sphere has cardinality $c_m \ge 2$ (and in particular whenever
  $\{c_n\}$ is unbounded).
* `Papers.arxiv_2112_08323.rayGraph`, `Papers.arxiv_2112_08323.isTree_rayGraph`,
  `Papers.arxiv_2112_08323.levelCard_rayGraph`,
  `Papers.arxiv_2112_08323.exists_isNormPreserving_on_rayGraph`: sharpness of the
  unbounded-sphere standing hypothesis on the infinite ray graph ($c_n = 1$ for all
  $n \in \mathbb{N}$), where the identity operator $\mathbb{T}_p \to \mathbb{T}_\infty$ is
  norm-preserving for every $0 < p < \infty$.

## Source correspondence

* `main.tex`,  (lines 1236–1322), together with
  the standing unbounded-sphere convention in  (lines 381–382).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_08323

/-! ### Fiberwise bounds and norm formulas for operators into $\mathbb{T}_{\sigma_2,\infty}$ -/

section FiberHelpers

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
  {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}

private theorem levelCard_dist_rpow_pos (hT : T.IsTree) (y : V) (r : ℝ) :
    0 < (levelCard T o (T.dist o y) : ℝ) ^ r := by
  have hy_mem : y ∈ levelSphere T o (T.dist o y) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o y) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨y, hy_mem⟩
  exact Real.rpow_pos_of_pos hc_pos r

private theorem fiber_term_eq_norm_normalizedPoint (y : V) (x : {x : V // φ x = y})
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal) =
      σ₂ x.1 * ‖hW.clm (normalizedPoint T hT o σ₁ hσ₁ p y) x.1‖ := by
  have hcr_nn : 0 ≤ (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) :=
    (levelCard_dist_rpow_pos (o := o) hT y _).le
  have hval : 0 ≤ (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) / σ₁ y :=
    div_nonneg hcr_nn (hσ₁.nonneg y)
  rw [hW.clm_apply, weightedCompMap_apply, x.2, normalizedPoint_apply_self, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hval]
  ring

private theorem bddAbove_iso_fiber
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) (y : V) :
    BddAbove (Set.range fun x : {x : V // φ x = y} ↦
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)) := by
  refine ⟨‖hW.clm (normalizedPoint T hT o σ₁ hσ₁ p y)‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [fiber_term_eq_norm_normalizedPoint y x hW]
  exact mul_norm_apply_le_norm_top (hW.clm (normalizedPoint T hT o σ₁ hσ₁ p y)) x.1

private theorem norm_clm_normalizedPoint_eq_ciSup
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ))
    {y : V} (hy : ∃ x : V, φ x = y) :
    ‖hW.clm (normalizedPoint T hT o σ₁ hσ₁ p y)‖ =
      ⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal) := by
  let fy := normalizedPoint T hT o σ₁ hσ₁ p y
  let g : {x : V // φ x = y} → ℝ := fun x ↦
    σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
      (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)
  obtain ⟨x₀, hx₀⟩ := hy
  have hne : Nonempty {x : V // φ x = y} := ⟨⟨x₀, hx₀⟩⟩
  have hbdd : BddAbove (Set.range g) := bddAbove_iso_fiber hW y
  have hg_nn : ∀ x : {x : V // φ x = y}, 0 ≤ g x := fun x ↦
    mul_nonneg (div_nonneg (mul_nonneg (hσ₂.nonneg x.1) (norm_nonneg _)) (hσ₁.nonneg (φ x.1)))
      (levelCard_dist_rpow_pos (o := o) hT (φ x.1) _).le
  have hsup_nn : 0 ≤ ⨆ x : {x : V // φ x = y}, g x :=
    (hg_nn ⟨x₀, hx₀⟩).trans (le_ciSup hbdd ⟨x₀, hx₀⟩)
  refine le_antisymm ?_ ?_
  · rw [norm_top_le_iff hsup_nn]
    intro z
    by_cases hz : φ z = y
    · have hterm := fiber_term_eq_norm_normalizedPoint y ⟨z, hz⟩ hW
      exact hterm ▸ le_ciSup hbdd ⟨z, hz⟩
    · rw [hW.clm_apply, weightedCompMap_apply,
        normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hz, mul_zero, norm_zero, mul_zero]
      exact hsup_nn
  · refine ciSup_le fun x ↦ ?_
    rw [fiber_term_eq_norm_normalizedPoint y x hW]
    exact mul_norm_apply_le_norm_top (hW.clm fy) x.1

private theorem surjective_of_isNormPreserving (hp : 0 < p)
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ))
    (hiso : IsNormPreserving hW.clm) :
    Function.Surjective φ := by
  intro y
  by_contra hy
  let fy := normalizedPoint T hT o σ₁ hσ₁ p y
  have hzero : hW.clm fy = 0 := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hne : φ x ≠ y := fun hx ↦ hy ⟨x, hx⟩
    rw [hW.clm_apply, weightedCompMap_apply,
      normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hne, mul_zero, zero_apply]
  have hnorm1 : ‖hW.clm fy‖ = 1 := by
    rw [(isNormPreserving_iff _).mp hiso fy, norm_normalizedPoint T hT o σ₁ hσ₁ hp y]
  rw [hzero, norm_zero'] at hnorm1
  exact zero_ne_one hnorm1

private theorem norm_clm_eq_ciSup_of_fiber_sup_eq_one (hp : 0 < p)
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ))
    (hφ : Function.Surjective φ)
    (hsup : ∀ y : V, (⨆ x : {x : V // φ x = y},
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)) = 1)
    (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) :
    ‖hW.clm f‖ =
      ⨆ y : V, ‖f y‖ * σ₁ y / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by
  let K : V → ℝ := fun x ↦
    σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)
  let F : V → ℝ := fun y ↦
    ‖f y‖ * σ₁ y / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal)
  have hF_nn : ∀ y : V, 0 ≤ F y := fun y ↦
    div_nonneg (mul_nonneg (norm_nonneg (f y)) (hσ₁.nonneg y))
      (levelCard_dist_rpow_pos (o := o) hT y _).le
  have hfactor : ∀ x : V, σ₂ x * ‖hW.clm f x‖ = K x * F (φ x) := by
    intro x
    have hσ_ne : σ₁ (φ x) ≠ 0 := hσ₁.ne_zero (φ x)
    have hcr_ne : (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) ≠ 0 :=
      (levelCard_dist_rpow_pos (o := o) hT (φ x) _).ne'
    dsimp only [K, F]
    rw [hW.clm_apply, weightedCompMap_apply, norm_mul]
    field_simp [hσ_ne, hcr_ne]
  have hK_le_one : ∀ x : V, K x ≤ 1 := fun x ↦
    (le_ciSup (bddAbove_iso_fiber hW (φ x)) ⟨x, rfl⟩).trans_eq (hsup (φ x))
  have hbddF : BddAbove (Set.range F) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hcr_pos := levelCard_dist_rpow_pos (o := o) hT y (1 / p.toReal)
    have hpt := norm_apply_le hp f y
    dsimp only [F]
    rw [div_le_iff₀ hcr_pos]
    have hmul := mul_le_mul_of_nonneg_right hpt (hσ₁.nonneg y)
    have hσ_ne : σ₁ y ≠ 0 := hσ₁.ne_zero y
    calc
      ‖f y‖ * σ₁ y ≤
          (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) / σ₁ y * ‖f‖ * σ₁ y := hmul
      _ = ‖f‖ * (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by
        field_simp [hσ_ne]
  have hsupF_nn : 0 ≤ ⨆ y : V, F y := (hF_nn o).trans (le_ciSup hbddF o)
  have : Nonempty V := hT.connected.nonempty
  refine le_antisymm ?_ ?_
  · rw [norm_top_le_iff hsupF_nn]
    intro x
    calc
      σ₂ x * ‖hW.clm f x‖ = K x * F (φ x) := hfactor x
      _ ≤ 1 * F (φ x) := mul_le_mul_of_nonneg_right (hK_le_one x) (hF_nn (φ x))
      _ = F (φ x) := one_mul _
      _ ≤ ⨆ y : V, F y := le_ciSup hbddF (φ x)
  · refine ciSup_le fun y ↦ ?_
    change F y ≤ ‖hW.clm f‖
    rcases eq_or_lt_of_le (hF_nn y) with hFy0 | hFy_pos
    · rw [← hFy0]
      exact norm_nonneg' (hW.clm f)
    · obtain ⟨x₀, hx₀⟩ := hφ y
      have : Nonempty {x : V // φ x = y} := ⟨⟨x₀, hx₀⟩⟩
      have h1 : (1 : ℝ) ≤ ‖hW.clm f‖ / F y := by
        rw [← hsup y]
        refine ciSup_le fun x ↦ (le_div_iff₀ hFy_pos).mpr ?_
        have hfx : K x.1 * F y = σ₂ x.1 * ‖hW.clm f x.1‖ := by
          calc
            K x.1 * F y = K x.1 * F (φ x.1) := by rw [x.2]
            _ = σ₂ x.1 * ‖hW.clm f x.1‖ := (hfactor x.1).symm
        dsimp only [K] at hfx
        rw [hfx]
        exact mul_norm_apply_le_norm_top (hW.clm f) x.1
      have h2 := (le_div_iff₀ hFy_pos).mp h1
      linarith

end FiberHelpers

/-! ### Isometric weighted composition operators on $\mathbb{T}_{\sigma,\infty}$ -/

section TopToTop

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
  {ψ : V → ℂ} {φ : V → V}

/-- Every fiber $\{x \in V \mid \varphi(x) = y\}$ of a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$ has a bounded
weight-symbol ratio $\frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(\varphi(x))}$. -/
theorem bddAbove_iso_fiber_top_top
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    ∀ y : V, BddAbove (Set.range fun x : {x : V // φ x = y} ↦
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) := by
  intro y
  simpa using bddAbove_iso_fiber hW y

/-- A bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$ preserves the
Hardy norm if and only if $\varphi$ is surjective and every fiber supremum equals $1$. -/
theorem isNormPreserving_weightedComp_top_top_iff
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    IsNormPreserving hW.clm ↔
      Function.Surjective φ ∧
        ∀ y : V, (⨆ x : {x : V // φ x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) = 1 := by
  constructor
  · intro hiso
    have hφ : Function.Surjective φ :=
      surjective_of_isNormPreserving ENNReal.zero_lt_top hW hiso
    refine ⟨hφ, fun y ↦ ?_⟩
    have hnorm := norm_clm_normalizedPoint_eq_ciSup hW (hφ y)
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one] at hnorm
    rw [← hnorm, (isNormPreserving_iff _).mp hiso,
      norm_normalizedPoint T hT o σ₁ hσ₁ ENNReal.zero_lt_top y]
  · rintro ⟨hφ, hsup⟩
    rw [isNormPreserving_iff]
    intro f
    have hsup' : ∀ y : V, (⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / (∞ : ℝ≥0∞).toReal)) = 1 := by
      intro y
      simpa using hsup y
    have hnorm := norm_clm_eq_ciSup_of_fiber_sup_eq_one ENNReal.zero_lt_top hW hφ hsup' f
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, div_one] at hnorm
    rw [hnorm, norm_eq_ciSup_top]
    congr 1
    ext y
    ring

/-- Metric-isometry characterization of a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$. -/
theorem isometry_weightedComp_top_top_iff
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    Isometry hW.clm ↔
      Function.Surjective φ ∧
        ∀ y : V, (⨆ x : {x : V // φ x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) = 1 := by
  have : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  rw [← isNormPreserving_iff_isometry, isNormPreserving_weightedComp_top_top_iff]

/-- Unconditional characterization: $W_{\psi,\varphi}$ defines an isometric continuous linear
operator $\mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$ if and only if $\varphi$
is surjective, each fiber ratio is bounded above, and every fiber supremum equals $1$. -/
theorem exists_isometry_weightedComp_top_top_iff :
    (∃ hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ),
      Isometry hW.clm) ↔
      Function.Surjective φ ∧
        (∀ y : V, BddAbove (Set.range fun x : {x : V // φ x = y} ↦
          σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1))) ∧
        ∀ y : V, (⨆ x : {x : V // φ x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) = 1 := by
  constructor
  · rintro ⟨hW, hiso⟩
    obtain ⟨hφ, hsup⟩ := (isometry_weightedComp_top_top_iff hW).mp hiso
    exact ⟨hφ, bddAbove_iso_fiber_top_top hW, hsup⟩
  · rintro ⟨hφ, hbdd_fiber, hsup⟩
    have hratio_le_one : ∀ x : V, σ₂ x * ‖ψ x‖ / σ₁ (φ x) ≤ 1 := by
      intro x
      have hle := le_ciSup (hbdd_fiber (φ x)) ⟨x, rfl⟩
      simpa [hsup (φ x)] using hle
    have hpt_le : ∀ (f : WeightedTreeHardy T hT o σ₁ hσ₁ ∞) (x : V),
        σ₂ x * ‖weightedCompMap ψ φ f x‖ ≤ ‖f‖ := by
      intro f x
      have hσ_ne : σ₁ (φ x) ≠ 0 := hσ₁.ne_zero (φ x)
      have hrewrite : σ₂ x * ‖weightedCompMap ψ φ f x‖ =
          (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) * (σ₁ (φ x) * ‖f (φ x)‖) := by
        rw [weightedCompMap_apply, norm_mul]
        field_simp [hσ_ne]
      rw [hrewrite]
      calc
        (σ₂ x * ‖ψ x‖ / σ₁ (φ x)) * (σ₁ (φ x) * ‖f (φ x)‖)
          ≤ 1 * (σ₁ (φ x) * ‖f (φ x)‖) :=
            mul_le_mul_of_nonneg_right (hratio_le_one x)
              (mul_nonneg (hσ₁.nonneg (φ x)) (norm_nonneg _))
        _ = σ₁ (φ x) * ‖f (φ x)‖ := one_mul _
        _ ≤ ‖f‖ := mul_norm_apply_le_norm_top f (φ x)
    have hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ) := by
      rw [isBoundedHardyOp_iff_exists_bound ENNReal.zero_lt_top ENNReal.zero_lt_top]
      refine ⟨fun f ↦ ?_, 1, zero_le_one, fun f ↦ ?_⟩
      · rw [memWeightedTreeHardy_top_iff]
        exact ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact hpt_le f x⟩
      · have : Nonempty V := hT.connected.nonempty
        rw [hardyNorm_top, one_mul]
        exact ciSup_le (hpt_le f)
    exact ⟨hW, (isometry_weightedComp_top_top_iff hW).mpr ⟨hφ, hsup⟩⟩

end TopToTop

/-! ### Nonexistence of isometric weighted composition operators from $\mathbb{T}_{\sigma_1,p}$ to
$\mathbb{T}_{\sigma_2,\infty}$ ($0 < p < \infty$) -/

section FiniteToTop

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
  {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}

/-- If some level sphere of $(T, o)$ has cardinality at least $2$, then for $0 < p < \infty$ there
is no norm-preserving weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$. -/
theorem not_isNormPreserving_weightedComp_to_top_of_two_le_levelCard
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hm : ∃ m : ℕ, 2 ≤ levelCard T o m)
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    ¬ IsNormPreserving hW.clm := by
  intro hiso
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hφ : Function.Surjective φ := surjective_of_isNormPreserving hp0 hW hiso
  have hsup : ∀ y : V, (⨆ x : {x : V // φ x = y},
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)) = 1 := by
    intro y
    rw [← norm_clm_normalizedPoint_eq_ciSup hW (hφ y), (isNormPreserving_iff _).mp hiso,
      norm_normalizedPoint T hT o σ₁ hσ₁ hp0 y]
  have hnorm_formula : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      ‖hW.clm f‖ =
        ⨆ y : V, ‖f y‖ * σ₁ y / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) :=
    norm_clm_eq_ciSup_of_fiber_sup_eq_one hp0 hW hφ hsup
  obtain ⟨m, hm2⟩ := hm
  have hcard_gt : 1 < (levelSphere T o m).card := by
    rw [← levelCard_def]
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp hcard_gt
  have hd₁ : T.dist o y₁ = m := (mem_levelSphere hT o m).mp hy₁
  have hd₂ : T.dist o y₂ = m := (mem_levelSphere hT o m).mp hy₂
  have hc_pos : 0 < (levelCard T o m : ℝ) := by
    have : 0 < levelCard T o m := by omega
    exact_mod_cast this
  have hcr_pos : 0 < (levelCard T o m : ℝ) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos hc_pos _
  let g : WeightedTreeHardy T hT o σ₁ hσ₁ p :=
    ((1 / (2 * σ₁ y₁) : ℝ) : ℂ) • pointIndicator T hT o σ₁ hσ₁ p y₁ +
      ((1 / (3 * σ₁ y₂) : ℝ) : ℂ) • pointIndicator T hT o σ₁ hσ₁ p y₂
  have hg_y₁ : ‖g y₁‖ * σ₁ y₁ = 1 / 2 := by
    have hpos : 0 < 2 * σ₁ y₁ := mul_pos zero_lt_two (hσ₁.pos y₁)
    have hval : g y₁ = ((1 / (2 * σ₁ y₁) : ℝ) : ℂ) := by
      simp [g, pointIndicator_apply_of_ne T hT o σ₁ hσ₁ p hy12]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le)]
    field_simp [(hσ₁.ne_zero y₁)]
  have hg_y₂ : ‖g y₂‖ * σ₁ y₂ = 1 / 3 := by
    have hpos : 0 < 3 * σ₁ y₂ := mul_pos (by norm_num) (hσ₁.pos y₂)
    have hval : g y₂ = ((1 / (3 * σ₁ y₂) : ℝ) : ℂ) := by
      simp [g, pointIndicator_apply_of_ne T hT o σ₁ hσ₁ p hy12.symm]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le)]
    field_simp [(hσ₁.ne_zero y₂)]
  have hg_other : ∀ x : V, x ≠ y₁ → x ≠ y₂ → g x = 0 := by
    intro x hx₁ hx₂
    simp [g, pointIndicator_apply_of_ne T hT o σ₁ hσ₁ p hx₁,
      pointIndicator_apply_of_ne T hT o σ₁ hσ₁ p hx₂]
  have hmean_m : levelMean T o σ₁ p.toReal m g =
      ((1 / (levelCard T o m : ℝ)) *
        ((1 / 2 : ℝ) ^ p.toReal + (1 / 3 : ℝ) ^ p.toReal)) ^ (1 / p.toReal) := by
    classical
    rw [levelMean_def]
    congr 2
    have hsub : ({y₁, y₂} : Finset V) ⊆ levelSphere T o m := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_eq : (∑ x ∈ levelSphere T o m, σ₁ x ^ p.toReal * ‖g x‖ ^ p.toReal) =
        ∑ x ∈ ({y₁, y₂} : Finset V), σ₁ x ^ p.toReal * ‖g x‖ ^ p.toReal := by
      refine (Finset.sum_subset hsub fun x _ hx ↦ ?_).symm
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [hg_other x hx.1 hx.2, norm_zero, Real.zero_rpow hpr.ne', mul_zero]
    rw [hsum_eq, Finset.sum_pair hy12,
      ← Real.mul_rpow (hσ₁.nonneg y₁) (norm_nonneg (g y₁)),
      ← Real.mul_rpow (hσ₁.nonneg y₂) (norm_nonneg (g y₂)),
      mul_comm (σ₁ y₁) ‖g y₁‖, hg_y₁, mul_comm (σ₁ y₂) ‖g y₂‖, hg_y₂]
  have hnorm_g : ‖g‖ ^ p.toReal =
      (1 / (levelCard T o m : ℝ)) * ((1 / 2 : ℝ) ^ p.toReal + (1 / 3 : ℝ) ^ p.toReal) := by
    have hge : levelMean T o σ₁ p.toReal m g ≤ ‖g‖ :=
      levelMean_le_norm hp0.ne' hp_top g m
    have hle : ‖g‖ ≤ levelMean T o σ₁ p.toReal m g := by
      rw [norm_le_iff_levelMean_le hp0.ne' hp_top]
      intro n
      by_cases hnm : n = m
      · subst hnm
        exact le_rfl
      · have hzero_n : levelMean T o σ₁ p.toReal n g = 0 := by
          rw [levelMean_def]
          have hs : (∑ x ∈ levelSphere T o n, σ₁ x ^ p.toReal * ‖g x‖ ^ p.toReal) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hdx : T.dist o x = n := (mem_levelSphere hT o n).mp hx
            have hx₁ : x ≠ y₁ := fun h ↦ hnm (by rw [← hdx, h, hd₁])
            have hx₂ : x ≠ y₂ := fun h ↦ hnm (by rw [← hdx, h, hd₂])
            rw [hg_other x hx₁ hx₂, norm_zero, Real.zero_rpow hpr.ne', mul_zero]
          rw [hs, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
        rw [hzero_n]
        exact levelMean_nonneg T o hσ₁ p.toReal m g
    have hsum_nn : 0 ≤ (1 / (levelCard T o m : ℝ)) *
        ((1 / 2 : ℝ) ^ p.toReal + (1 / 3 : ℝ) ^ p.toReal) := by positivity
    rw [le_antisymm hle hge, hmean_m, ← Real.rpow_mul hsum_nn,
      one_div_mul_cancel hpr.ne', Real.rpow_one]
  have hnorm_Wg : ‖hW.clm g‖ ^ p.toReal =
      (1 / (levelCard T o m : ℝ)) * (1 / 2 : ℝ) ^ p.toReal := by
    let F : V → ℝ := fun y ↦
      ‖g y‖ * σ₁ y / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal)
    have hFy₁ : F y₁ = (1 / 2 : ℝ) / (levelCard T o m : ℝ) ^ (1 / p.toReal) := by
      dsimp only [F]
      rw [hg_y₁, hd₁]
    have hFle : ∀ y : V, F y ≤ (1 / 2 : ℝ) / (levelCard T o m : ℝ) ^ (1 / p.toReal) := by
      intro y
      by_cases hy_eq₁ : y = y₁
      · rw [hy_eq₁, hFy₁]
      · by_cases hy_eq₂ : y = y₂
        · subst hy_eq₂
          dsimp only [F]
          rw [hg_y₂, hd₂]
          exact div_le_div_of_nonneg_right (by norm_num) hcr_pos.le
        · dsimp only [F]
          rw [hg_other y hy_eq₁ hy_eq₂, norm_zero, zero_mul, zero_div]
          positivity
    have hbddF : BddAbove (Set.range F) :=
      ⟨(1 / 2 : ℝ) / (levelCard T o m : ℝ) ^ (1 / p.toReal),
        by rintro _ ⟨y, rfl⟩; exact hFle y⟩
    have : Nonempty V := hT.connected.nonempty
    have hWg_eq : ‖hW.clm g‖ = (1 / 2 : ℝ) / (levelCard T o m : ℝ) ^ (1 / p.toReal) := by
      rw [hnorm_formula g]
      exact le_antisymm (ciSup_le hFle) (hFy₁ ▸ le_ciSup hbddF y₁)
    rw [hWg_eq, Real.div_rpow (by norm_num) hcr_pos.le,
      ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
    ring
  have heq_rpow : ‖hW.clm g‖ ^ p.toReal = ‖g‖ ^ p.toReal := by
    rw [(isNormPreserving_iff _).mp hiso g]
  rw [hnorm_Wg, hnorm_g] at heq_rpow
  have hthird_pos : 0 < (1 / 3 : ℝ) ^ p.toReal := Real.rpow_pos_of_pos (by norm_num) _
  have hinv_pos : 0 < 1 / (levelCard T o m : ℝ) := one_div_pos.mpr hc_pos
  have hlt : (1 / (levelCard T o m : ℝ)) * (1 / 2 : ℝ) ^ p.toReal <
      (1 / (levelCard T o m : ℝ)) * ((1 / 2 : ℝ) ^ p.toReal + (1 / 3 : ℝ) ^ p.toReal) :=
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hthird_pos) hinv_pos
  exact hlt.ne heq_rpow

/-- On a locally finite rooted tree $(T, o)$ whose sphere cardinalities $\{c_n\}$ are unbounded,
there is no norm-preserving weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ for
$0 < p < \infty$. -/
theorem not_isNormPreserving_weightedComp_to_top
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hc : ¬ BddAbove (Set.range (levelCard T o)))
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    ¬ IsNormPreserving hW.clm := by
  have hm : ∃ m : ℕ, 2 ≤ levelCard T o m := by
    by_contra hnot
    push Not at hnot
    refine hc ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hlt := hnot m
    omega
  exact not_isNormPreserving_weightedComp_to_top_of_two_le_levelCard hp0 hp_top hm hW

/-- In the Banach regime $1 \le p < \infty$, on a locally finite rooted tree $(T, o)$ with
unbounded sphere cardinalities $\{c_n\}$, there is no isometric weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$. -/
theorem not_isometry_weightedComp_to_top [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hc : ¬ BddAbove (Set.range (levelCard T o)))
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    ¬ Isometry hW.clm := by
  have : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  rw [← isNormPreserving_iff_isometry]
  exact not_isNormPreserving_weightedComp_to_top (zero_lt_one.trans_le hp.out) hp_top hc hW

end FiniteToTop

/-! ### Sharpness of the unbounded-sphere hypothesis on the infinite ray ($c_n = 1$) -/

section RaySharpness

/-- The infinite ray graph on $\mathbb{N}$, with edges $\{n, n + 1\}$ for all
$n \in \mathbb{N}$. -/
def rayGraph : SimpleGraph ℕ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp]
theorem rayGraph_adj (i j : ℕ) : rayGraph.Adj i j ↔ i + 1 = j ∨ j + 1 = i := Iff.rfl

instance instLocallyFiniteRayGraph : rayGraph.LocallyFinite := fun i ↦
  Fintype.ofFinset (if i = 0 then {1} else {i - 1, i + 1}) fun j ↦ by
    split_ifs with hi <;> simp [SimpleGraph.mem_neighborSet, hi] <;> omega

private theorem rayGraph_reachable_zero : ∀ n : ℕ, rayGraph.Reachable 0 n
  | 0 => SimpleGraph.Reachable.refl 0
  | n + 1 => (rayGraph_reachable_zero n).trans (SimpleGraph.Adj.reachable (Or.inl rfl))

private theorem rayGraph_walk_delete_succ_le (n : ℕ) :
    ∀ {u v : ℕ} (_ : (rayGraph.deleteEdges {s(n, n + 1)}).Walk u v), u ≤ n → v ≤ n
  | _, _, .nil, hu => hu
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj q, ha => by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, rayGraph_adj] at hadj
    rcases hadj with ⟨hab, hne⟩
    have hb : b ≤ n := by
      rcases hab with rfl | rfl
      · by_cases han : a = n
        · subst han
          exact absurd rfl hne
        · omega
      · omega
    exact rayGraph_walk_delete_succ_le n q hb

private theorem rayGraph_not_reachable_delete_succ (n : ℕ) :
    ¬ (rayGraph.deleteEdges {s(n, n + 1)}).Reachable n (n + 1) := by
  rintro ⟨w⟩
  have hle := rayGraph_walk_delete_succ_le n w le_rfl
  omega

/-- The infinite ray graph on $\mathbb{N}$ is a tree. -/
theorem isTree_rayGraph : rayGraph.IsTree where
  connected :=
    { preconnected := fun u v ↦ (rayGraph_reachable_zero u).symm.trans (rayGraph_reachable_zero v)
      nonempty := ⟨0⟩ }
  isAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v hadj
    rcases hadj with rfl | rfl
    · rw [SimpleGraph.isBridge_iff]
      exact rayGraph_not_reachable_delete_succ u
    · rw [Sym2.eq_swap, SimpleGraph.isBridge_iff]
      exact rayGraph_not_reachable_delete_succ v

private theorem rayGraph_walk_le_add_length :
    ∀ {u v : ℕ} (w : rayGraph.Walk u v), v ≤ u + w.length
  | _, _, .nil => by simp
  | a, _, .cons hadj q => by
    have hq := rayGraph_walk_le_add_length q
    simp only [SimpleGraph.Walk.length_cons]
    rcases hadj with rfl | rfl <;> omega

/-- Distance from the root $0$ to $n$ in `rayGraph` is $n$. -/
@[simp]
theorem rayGraph_dist_zero (n : ℕ) : rayGraph.dist 0 n = n := by
  refine le_antisymm ?_ ?_
  · induction n with
    | zero => simp
    | succ k ih =>
      have hadj : rayGraph.dist k (k + 1) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl rfl)
      calc
        rayGraph.dist 0 (k + 1) ≤ rayGraph.dist 0 k + rayGraph.dist k (k + 1) :=
          isTree_rayGraph.connected.dist_triangle
        _ ≤ k + 1 := by omega
  · obtain ⟨w, hw⟩ := isTree_rayGraph.connected.exists_walk_length_eq_dist 0 n
    have hle := rayGraph_walk_le_add_length w
    omega

private theorem levelSphere_rayGraph (n : ℕ) : levelSphere rayGraph 0 n = {n} := by
  ext k
  rw [mem_levelSphere isTree_rayGraph 0 n, rayGraph_dist_zero, Finset.mem_singleton]

/-- Every level sphere of `(rayGraph, 0)` has cardinality $1$. -/
@[simp]
theorem levelCard_rayGraph (n : ℕ) : levelCard rayGraph 0 n = 1 := by
  rw [levelCard_def, levelSphere_rayGraph, Finset.card_singleton]

/-- The sphere cardinalities of `(rayGraph, 0)` are bounded above. -/
theorem bddAbove_levelCard_rayGraph : BddAbove (Set.range (levelCard rayGraph 0)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩

private theorem levelMean_rayGraph_one {r : ℝ} (hr : 0 < r) (n : ℕ) (f : ℕ → ℂ) :
    levelMean rayGraph 0 1 r n f = ‖f n‖ := by
  rw [levelMean_def, levelCard_rayGraph, levelSphere_rayGraph]
  simp only [Nat.cast_one, div_one, Finset.sum_singleton, Pi.one_apply, Real.one_rpow, one_mul]
  rw [← Real.rpow_mul (norm_nonneg (f n)), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- On the infinite ray `(rayGraph, 0)` (where $c_n = 1$ for all $n \in \mathbb{N}$), for every
$0 < p < \infty$ the identity weighted composition map `weightedCompMap 1 id` defines a bounded
norm-preserving operator $\mathbb{T}_p \to \mathbb{T}_\infty$, showing that the unbounded-sphere
standing hypothesis is sharp. -/
theorem exists_isNormPreserving_on_rayGraph {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞) :
    ∃ hW : IsBoundedHardyOp rayGraph isTree_rayGraph 0 1 isWeight_one p 1 isWeight_one ∞
        (weightedCompMap 1 id),
      IsNormPreserving hW.clm := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hmap : ∀ f : ℕ → ℂ, weightedCompMap (1 : ℕ → ℂ) id f = f := by
    intro f
    ext n
    simp
  have hmem_top : ∀ f : TreeHardy rayGraph isTree_rayGraph 0 p,
      MemWeightedTreeHardy rayGraph 0 1 ∞ (weightedCompMap 1 id ⇑f) := by
    intro f
    rw [hmap, memWeightedTreeHardy_top_iff]
    have hmem_p :=
      (memWeightedTreeHardy_iff_bddAbove rayGraph 0 1 hp0.ne' hp_top).mp (mem_hardy f)
    obtain ⟨M, hM⟩ := hmem_p
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [levelMean_rayGraph_one hpr n f] using hM ⟨n, rfl⟩
  have hnorm_eq : ∀ f : TreeHardy rayGraph isTree_rayGraph 0 p,
      hardyNorm rayGraph 0 1 ∞ (weightedCompMap 1 id ⇑f) = ‖f‖ := by
    intro f
    rw [hmap, hardyNorm_top, norm_eq_ciSup_levelMean hp0.ne' hp_top]
    congr 1
    ext n
    rw [Pi.one_apply, one_mul, levelMean_rayGraph_one hpr n f]
  have hW : IsBoundedHardyOp rayGraph isTree_rayGraph 0 1 isWeight_one p 1 isWeight_one ∞
      (weightedCompMap 1 id) := by
    rw [isBoundedHardyOp_iff_exists_bound hp0 ENNReal.zero_lt_top]
    exact ⟨hmem_top, 1, zero_le_one, fun f ↦ by rw [hnorm_eq f, one_mul]⟩
  refine ⟨hW, (isNormPreserving_iff _).mpr fun f ↦ ?_⟩
  rw [norm_def, hW.coe_clm_apply]
  exact hnorm_eq f

end RaySharpness

end Papers.arxiv_2112_08323
