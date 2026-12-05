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
public import Papers.arxiv_2103_04790.CVaRApproximation
public import PaperLib.Optimization.Minimax.StochasticMinimax
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Binary Mixed-Integer Convex Linearization and Example 1

Formalization of Section 3.4 (Theorem 3, Remarks 7–8, and Example 1) of Yining Gu and
Yanjun Wang, *Distributionally Robust Joint Chance-Constrained Programming with Wasserstein
Metric* (`arXiv:2103.04790`). Section 4 applications (the transportation decision problem and
Example 2 binary DRMKP) are formalized in `Papers.«arxiv-2103.04790».Applications`.

## Main declarations

- **Theorem 3 & Remarks 7–8**:
  `Papers.«arxiv-2103.04790».mccormick_binary_iff`,
  `Papers.«arxiv-2103.04790».theorem3_convex_Z_C2_hat`,
  `Papers.«arxiv-2103.04790».theorem3_binary_eq`,
  `Papers.«arxiv-2103.04790».theorem3_binary_reformulation`,
  `Papers.«arxiv-2103.04790».remark7_binary_opt_eq`,
  `Papers.«arxiv-2103.04790».remark8_corollary2_provides_M`.
- **Example 1**:
  `Papers.«arxiv-2103.04790».IsExample1Feasible`,
  `Papers.«arxiv-2103.04790».example1Mu`,
  `Papers.«arxiv-2103.04790».example1_Z_C2_univ_eq`,
  `Papers.«arxiv-2103.04790».example1_lower_bound`,
  `Papers.«arxiv-2103.04790».example1_upper_bound_nonzero`,
  `Papers.«arxiv-2103.04790».example1_repaired_upper_bound`,
  `Papers.«arxiv-2103.04790».example1_repaired_theorem3_exact`.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`):
- Section 3, Theorem 3 (`\label{11}`, eqs. (28a)–(28e), lines 524–560) and Remarks 7–8
  (lines 561–565).
- Section 3, Example 1 (eqs. (29)–(32), lines 567–606).

## Axiom profile

All results in this module are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open Set Filter Topology MeasureTheory
open scoped Matrix ENNReal BigOperators

/-! ### Section 1: Theorem 3 (Binary McCormick Linearization) and Remarks 7–8 -/

section Theorem3

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **McCormick binary linearization identity**: for `x_r ∈ {0, 1}` and `0 ≤ α ≤ M`, the four
McCormick inequalities `0 ≤ y ≤ M x_r` and `α - M (1 - x_r) ≤ y ≤ α` are equivalent to
`y = α * x_r`. -/
theorem mccormick_binary_iff {x_r α M y : ℝ} (hx : x_r = 0 ∨ x_r = 1)
    (hα0 : 0 ≤ α) (hαM : α ≤ M) :
    (0 ≤ y ∧ y ≤ M * x_r ∧ α - M * (1 - x_r) ≤ y ∧ y ≤ α) ↔ y = α * x_r := by
  rcases hx with rfl | rfl <;> constructor <;> intro h
  · linarith
  · subst h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith
  · subst h; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Forward McCormick implication without requiring `α ≤ M`: for `x_r ∈ {0, 1}`, the McCormick
inequalities always force `y = α * x_r`. -/
private lemma mccormick_binary_eq {x_r α M y : ℝ} (hx : x_r = 0 ∨ x_r = 1)
    (h : 0 ≤ y ∧ y ≤ M * x_r ∧ α - M * (1 - x_r) ≤ y ∧ y ≤ α) :
    y = α * x_r := by
  rcases hx with rfl | rfl <;> linarith

/-- **Convexity of `Ẑ_{C_2}` (Theorem 3 / Remark 7)**: the lifted McCormick constraint system
(28a)–(28e) defines a convex set `Z_C2_hat ⊆ ℝ^n`. -/
theorem theorem3_convex_Z_C2_hat (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ) :
    Convex ℝ (Z_C2_hat e Ξ ζ δ A a b h M ε) := by
  intro x₁ hx₁ x₂ hx₂ u v hu hv huv
  obtain ⟨lam₁, s₁, z₁, α₁, y₁, h₁⟩ := mem_Z_C2_hat_iff.mp hx₁
  obtain ⟨lam₂, s₂, z₂, α₂, y₂, h₂⟩ := mem_Z_C2_hat_iff.mp hx₂
  rw [isZC2HatFeasible_iff] at h₁ h₂
  obtain ⟨hobj₁, hGf₁, hmc₁, hnorm₁, hlam₁, hα₁, hs₁⟩ := h₁
  obtain ⟨hobj₂, hGf₂, hmc₂, hnorm₂, hlam₂, hα₂, hs₂⟩ := h₂
  rw [mem_Z_C2_hat_iff]
  refine ⟨u * lam₁ + v * lam₂, fun i ↦ u * s₁ i + v * s₂ i,
    fun i t ↦ u • z₁ i t + v • z₂ i t, fun t ↦ u * α₁ t + v * α₂ t,
    fun t ↦ u • y₁ t + v • y₂ t, ?_⟩
  rw [isZC2HatFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, by nlinarith, fun t ↦ by nlinarith [hα₁ t, hα₂ t],
    fun i ↦ by nlinarith [hs₁ i, hs₂ i]⟩
  · have hsum : ∑ i : Fin N, (u * s₁ i + v * s₂ i) =
        u * ∑ i : Fin N, s₁ i + v * ∑ i : Fin N, s₂ i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left hobj₁ hu
    have h2 := mul_le_mul_of_nonneg_left hobj₂ hv
    have heq : u * ε + v * ε = ε := by rw [← add_mul, huv, one_mul]
    linarith
  · intro i t
    rw [G_f_hat_add_coe_le_zero_iff]
    intro ξ hξ
    have hp₁ := G_f_hat_add_coe_le_zero_iff.mp (hGf₁ i t) ξ hξ
    have hp₂ := G_f_hat_add_coe_le_zero_iff.mp (hGf₂ i t) ξ hξ
    have hfhat_lin : f_hat A a b h t (u * α₁ t + v * α₂ t) (u • y₁ t + v • y₂ t) ξ =
        u * f_hat A a b h t (α₁ t) (y₁ t) ξ + v * f_hat A a b h t (α₂ t) (y₂ t) ξ := by
      simp only [f_hat_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_smul, mul_smul,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hfhat_lin]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hp₁ hu
    have h2 := mul_le_mul_of_nonneg_left hp₂ hv
    have hcomb : u * 1 + v * 1 = 1 := by linarith
    linarith
  · intro r t
    obtain ⟨hy1_nn, hy1_Mx, hy1_lb, hy1_ub⟩ := hmc₁ r t
    obtain ⟨hy2_nn, hy2_Mx, hy2_lb, hy2_ub⟩ := hmc₂ r t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : u * (1 - x₁ r) + v * (1 - x₂ r) = 1 - (u * x₁ r + v * x₂ r) := by
      linear_combination huv
    refine ⟨by nlinarith, ?_, ?_, ?_⟩
    · have ha := mul_le_mul_of_nonneg_left hy1_Mx hu
      have hb := mul_le_mul_of_nonneg_left hy2_Mx hv
      linarith
    · have ha := mul_le_mul_of_nonneg_left hy1_lb hu
      have hb := mul_le_mul_of_nonneg_left hy2_lb hv
      have hM : M t * (1 - (u * x₁ r + v * x₂ r)) =
          u * (M t * (1 - x₁ r)) + v * (M t * (1 - x₂ r)) := by
        rw [← h1]; ring
      linarith
    · have ha := mul_le_mul_of_nonneg_left hy1_ub hu
      have hb := mul_le_mul_of_nonneg_left hy2_ub hv
      linarith
  · intro i t
    have htri : dualNorm e (u • z₁ i t + v • z₂ i t) ≤
        u * dualNorm e (z₁ i t) + v * dualNorm e (z₂ i t) := by
      calc dualNorm e (u • z₁ i t + v • z₂ i t)
          ≤ dualNorm e (u • z₁ i t) + dualNorm e (v • z₂ i t) := dualNorm_add_le e _ _
        _ = |u| * dualNorm e (z₁ i t) + |v| * dualNorm e (z₂ i t) := by
            rw [dualNorm_smul, dualNorm_smul]
        _ = u * dualNorm e (z₁ i t) + v * dualNorm e (z₂ i t) := by
            rw [abs_of_nonneg hu, abs_of_nonneg hv]
    have h1 := mul_le_mul_of_nonneg_left (hnorm₁ i t) hu
    have h2 := mul_le_mul_of_nonneg_left (hnorm₂ i t) hv
    linarith

/-- **Theorem 3 (equality part `S ∩ Ẑ_{C_2} = S ∩ Z_{C_2}`)**: for binary decisions
`S ⊆ {0, 1}^n` and bi-affine constraints `affineConstraint A a b h`, if every `x ∈ S ∩ Z_{C_2}`
admits a feasible witness `(lam, s, z, α)` with `∀ t, α t ≤ M t`, then
`S ∩ Z_C2_hat = S ∩ Z_C2`. -/
theorem theorem3_binary_eq (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ)
    {S : Set (Fin n → ℝ)}
    (hS_bin : S ⊆ {x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1})
    (hM : ∀ x ∈ S, x ∈ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε →
      ∃ lam s z α, IsZC2Feasible e Ξ ζ δ (affineConstraint A a b h) ε x lam s z α ∧
        ∀ t : Fin T, α t ≤ M t) :
    S ∩ Z_C2_hat e Ξ ζ δ A a b h M ε =
      S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε := by
  ext x
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hxS, hxHat⟩
    refine ⟨hxS, ?_⟩
    obtain ⟨lam, s, z, α, y, hfeas⟩ := mem_Z_C2_hat_iff.mp hxHat
    rw [isZC2HatFeasible_iff] at hfeas
    obtain ⟨hobj, hGf, hmc, hnorm, hlam, hα, hs⟩ := hfeas
    have hy_eq : ∀ t : Fin T, y t = α t • x := by
      intro t
      funext r
      exact mccormick_binary_eq (hS_bin hxS r) (hmc r t)
    rw [mem_Z_C2_iff]
    refine ⟨lam, s, z, α, ?_⟩
    rw [isZC2Feasible_iff]
    refine ⟨hobj, ?_, hnorm, hlam, hα, hs⟩
    intro i t
    rw [G_f_add_coe_le_zero_iff]
    intro ξ hξ
    have hp := G_f_hat_add_coe_le_zero_iff.mp (hGf i t) ξ hξ
    rw [hy_eq t, f_hat_smul_eq] at hp
    exact hp
  · rintro ⟨hxS, hxC2⟩
    refine ⟨hxS, ?_⟩
    obtain ⟨lam, s, z, α, hfeas, hαM⟩ := hM x hxS hxC2
    rw [isZC2Feasible_iff] at hfeas
    obtain ⟨hobj, hGf, hnorm, hlam, hα, hs⟩ := hfeas
    rw [mem_Z_C2_hat_iff]
    refine ⟨lam, s, z, α, fun t ↦ α t • x, ?_⟩
    rw [isZC2HatFeasible_iff]
    refine ⟨hobj, ?_, ?_, hnorm, hlam, hα, hs⟩
    · intro i t
      rw [G_f_hat_add_coe_le_zero_iff]
      intro ξ hξ
      have hp := G_f_add_coe_le_zero_iff.mp (hGf i t) ξ hξ
      rw [f_hat_smul_eq]
      exact hp
    · intro r t
      exact (mccormick_binary_iff (hS_bin hxS r) (hα t) (hαM t)).mpr rfl

/-- Bi-affine constraints are convex in `ξ` on any convex set `Ξ`. -/
private lemma affineConstraint_convexOn_xi (A : Fin T → Matrix (Fin m) (Fin n) ℝ)
    (a : Fin T → Fin m → ℝ) (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ)
    {Ξ : Set (Fin m → ℝ)} (hΞ_conv : Convex ℝ Ξ) (t : Fin T) (x : Fin n → ℝ) :
    ConvexOn ℝ Ξ (affineConstraint A a b h t x) := by
  refine ⟨hΞ_conv, fun ξ₁ _ ξ₂ _ u v _ _ huv ↦ ?_⟩
  simp only [affineConstraint_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : (1 : ℝ) = u + v := huv.symm
  have hlin : (A t *ᵥ x + a t) ⬝ᵥ ξ₁ * u + (A t *ᵥ x + a t) ⬝ᵥ ξ₂ * v +
      b t ⬝ᵥ x + h t =
      u * ((A t *ᵥ x + a t) ⬝ᵥ ξ₁ + b t ⬝ᵥ x + h t) +
      v * ((A t *ᵥ x + a t) ⬝ᵥ ξ₂ + b t ⬝ᵥ x + h t) := by
    linear_combination (b t ⬝ᵥ x + h t) * h1
  linarith

/-- Bi-affine constraints are continuous in `ξ`. -/
private lemma affineConstraint_continuous_xi (A : Fin T → Matrix (Fin m) (Fin n) ℝ)
    (a : Fin T → Fin m → ℝ) (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ)
    (t : Fin T) (x : Fin n → ℝ) :
    Continuous (affineConstraint A a b h t x) := by
  have hfun : affineConstraint A a b h t x =
      fun ξ ↦ (∑ k : Fin m, (A t *ᵥ x + a t) k * ξ k) + b t ⬝ᵥ x + h t := by
    funext ξ; simp [affineConstraint_apply, dotProduct]
  rw [hfun]
  fun_prop

/-- Bi-affine constraints are continuous in `x`. -/
private lemma affineConstraint_continuous_x (A : Fin T → Matrix (Fin m) (Fin n) ℝ)
    (a : Fin T → Fin m → ℝ) (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ)
    (t : Fin T) (ξ : Fin m → ℝ) :
    Continuous (fun x ↦ affineConstraint A a b h t x ξ) := by
  have hfun : (fun x ↦ affineConstraint A a b h t x ξ) =
      fun x ↦ (∑ k : Fin m, ((∑ r : Fin n, A t k r * x r) + a t k) * ξ k) +
        (∑ r : Fin n, b t r * x r) + h t := by
    funext x
    simp [affineConstraint_apply, dotProduct, Matrix.mulVec]
  rw [hfun]
  fun_prop

/-- **Theorem 3 (`\label{11}`)**: under binary decisions `S ⊆ {0, 1}^n`, bi-affine constraints,
a valid upper bound `M` on `α`, and Assumptions `(A2)`–`(A3)` (`N ≥ 1`, `T ≥ 1`, closed convex
nonempty `Ξ`, `ζ_i ∈ Ξ`, `δ > 0`, `0 < ε < 1`), the convex lifted set `Ẑ_{C_2}` satisfies
`S ∩ Ẑ_{C_2} = S ∩ Z_{C_2} ⊆ S ∩ Z_D`. -/
theorem theorem3_binary_reformulation [NeZero T] [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i : Fin N, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 < δ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {S : Set (Fin n → ℝ)}
    (hS_bin : S ⊆ {x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1})
    (hM : ∀ x ∈ S, x ∈ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε →
      ∃ lam s z α, IsZC2Feasible e Ξ ζ δ (affineConstraint A a b h) ε x lam s z α ∧
        ∀ t : Fin T, α t ≤ M t) :
    S ∩ Z_C2_hat e Ξ ζ δ A a b h M ε =
      S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε ∧
    S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε ⊆
      S ∩ Z_D e Ξ ζ δ (affineConstraint A a b h) ε := by
  refine ⟨theorem3_binary_eq e Ξ ζ δ A a b h M ε hS_bin hM, ?_⟩
  have hconv : ∀ t x, ConvexOn ℝ Ξ (affineConstraint A a b h t x) :=
    fun t x ↦ affineConstraint_convexOn_xi A a b h hΞ_conv t x
  have hcont : ∀ t x, ContinuousOn (affineConstraint A a b h t x) Ξ :=
    fun t x ↦ (affineConstraint_continuous_xi A a b h t x).continuousOn
  have hprop1 := proposition1_Z_C_eq_union e hΞ_ne hΞ_closed hΞ_conv hζ hδ hconv hcont hε0 hε1
  have hsub := Z_C_subset_Z_D e hΞ_ne hΞ_closed hΞ_conv ζ δ hconv hcont hε0
  intro x ⟨hxS, hxC2⟩
  refine ⟨hxS, hsub ?_⟩
  rw [hprop1]
  exact Or.inr hxC2

/-- **Remark 7**: optimizing a linear objective `cᵀ x` over `S ∩ Z_{C_2}` is equivalent to
optimizing over the mixed-integer convex set `S ∩ Ẑ_{C_2}`. -/
theorem remark7_binary_opt_eq (c : Fin n → ℝ) (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (M : Fin T → ℝ) (ε : ℝ)
    {S : Set (Fin n → ℝ)}
    (hS_bin : S ⊆ {x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1})
    (hM : ∀ x ∈ S, x ∈ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε →
      ∃ lam s z α, IsZC2Feasible e Ξ ζ δ (affineConstraint A a b h) ε x lam s z α ∧
        ∀ t : Fin T, α t ≤ M t) :
    sInf ((fun x ↦ c ⬝ᵥ x) '' (S ∩ Z_C2_hat e Ξ ζ δ A a b h M ε)) =
      sInf ((fun x ↦ c ⬝ᵥ x) '' (S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε)) ∧
    Convex ℝ (Z_C2_hat e Ξ ζ δ A a b h M ε) :=
  ⟨congrArg (fun U ↦ sInf ((fun x ↦ c ⬝ᵥ x) '' U))
      (theorem3_binary_eq e Ξ ζ δ A a b h M ε hS_bin hM),
    theorem3_convex_Z_C2_hat e Ξ ζ δ A a b h M ε⟩

/-- The binary hypercube `{0, 1}^n` is finite. -/
private lemma binaryCube_finite (n : ℕ) :
    ({x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1}).Finite := by
  have heq : {x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1} =
      Set.univ.pi (fun _ : Fin n ↦ ({0, 1} : Set ℝ)) := by
    ext x
    simp [Set.mem_pi]
  rw [heq]
  exact Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0

/-- **Remark 8**: Corollary 2 provides a sufficient condition for the existence of a valid positive
upper-bound vector `M` in Theorem 3 when every constraint is active on the binary set `S`. -/
theorem remark8_corollary2_provides_M [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) {ε : ℝ} (hε0 : 0 < ε)
    {S : Set (Fin n → ℝ)}
    (hS_bin : S ⊆ {x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1})
    (hactive : ∀ x ∈ S, activeIdx Ξ (affineConstraint A a b h) x = Set.univ) :
    ∃ M : Fin T → ℝ, (∀ t : Fin T, 0 < M t) ∧
      S ∩ Z_C2_hat e Ξ ζ δ A a b h M ε =
        S ∩ Z_C2 e Ξ ζ δ (affineConstraint A a b h) ε := by
  have hS_comp : IsCompact S := ((binaryCube_finite n).subset hS_bin).isCompact
  have hf_cont : ∀ t : Fin T, ∀ ξ ∈ Ξ,
      ContinuousOn (fun x ↦ affineConstraint A a b h t x ξ) S :=
    fun t ξ _ ↦ (affineConstraint_continuous_x A a b h t ξ).continuousOn
  obtain ⟨M, hM_pos, hM_bdd⟩ :=
    corollary2_alpha_bounded e (ζ := ζ) hS_comp hδ hf_cont hactive hε0
  refine ⟨M, hM_pos, theorem3_binary_eq e Ξ ζ δ A a b h M ε hS_bin ?_⟩
  intro x hxS hxC2
  obtain ⟨lam, s, z, α, hfeas⟩ := mem_Z_C2_iff.mp hxC2
  exact ⟨lam, s, z, α, hfeas, hM_bdd x hxS lam s z α hfeas⟩

end Theorem3

/-! ### Section 2: Example 1 (Unconstrained Support `Ξ = ℝ^m` and Repaired Upper Bound) -/

section Example1

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Feasibility predicate for system (29a)–(29d) of Example 1 when `Ξ = ℝ^m`. -/
def IsExample1Feasible (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (α : Fin T → ℝ) : Prop :=
  lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
  (∀ i : Fin N, ∀ t : Fin T, 1 - s i ≤ α t * affineConstraint A a b h t x (ζ i)) ∧
  (∀ t : Fin T, α t * dualNorm e (A t *ᵥ x + a t) - lam ≤ 0) ∧
  0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i)

theorem isExample1Feasible_def (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (lam : ℝ) (s : Fin N → ℝ) (α : Fin T → ℝ) :
    IsExample1Feasible e ζ δ A a b h ε x lam s α ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T, 1 - s i ≤ α t * affineConstraint A a b h t x (ζ i)) ∧
      (∀ t : Fin T, α t * dualNorm e (A t *ᵥ x + a t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) := by
  unfold IsExample1Feasible; exact Iff.rfl

@[simp]
theorem isExample1Feasible_iff {e : E ≃ₗ[ℝ] (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {A : Fin T → Matrix (Fin m) (Fin n) ℝ} {a : Fin T → Fin m → ℝ}
    {b : Fin T → Fin n → ℝ} {h : Fin T → ℝ} {ε : ℝ} {x : Fin n → ℝ}
    {lam : ℝ} {s : Fin N → ℝ} {α : Fin T → ℝ} :
    IsExample1Feasible e ζ δ A a b h ε x lam s α ↔
      lam * δ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε ∧
      (∀ i : Fin N, ∀ t : Fin T, 1 - s i ≤ α t * affineConstraint A a b h t x (ζ i)) ∧
      (∀ t : Fin T, α t * dualNorm e (A t *ᵥ x + a t) - lam ≤ 0) ∧
      0 ≤ lam ∧ (∀ t : Fin T, 0 ≤ α t) ∧ (∀ i : Fin N, 0 ≤ s i) :=
  isExample1Feasible_def ..

/-- A linear functional `ξ ↦ w ⬝ᵥ ξ` on `ℝ^m` is bounded above by `C` iff `w = 0` and `0 ≤ C`. -/
private lemma forall_dotProduct_le_iff {w : Fin m → ℝ} {C : ℝ} :
    (∀ ξ : Fin m → ℝ, w ⬝ᵥ ξ ≤ C) ↔ w = 0 ∧ 0 ≤ C := by
  constructor
  · intro hall
    have hw : w = 0 := by
      funext k
      by_contra hk
      let ξ : Fin m → ℝ := ((C + 1) / w k) • Pi.single k 1
      have hval : w ⬝ᵥ ξ = C + 1 := by
        simp only [ξ, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        exact div_mul_cancel₀ (C + 1) hk
      linarith [hall ξ]
    refine ⟨hw, ?_⟩
    simpa [hw] using hall 0
  · rintro ⟨rfl, hC⟩ ξ
    simpa using hC

/-- **Example 1 (eqs. (29a)–(29d))**: when `Ξ = ℝ^m` and `N ≥ 1`, `x ∈ Z_{C_2}` for bi-affine
constraints iff `(lam, s, α)` satisfies system (29a)–(29d). -/
theorem example1_Z_C2_univ_eq [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    x ∈ Z_C2 e Set.univ ζ δ (affineConstraint A a b h) ε ↔
      ∃ lam s α, IsExample1Feasible e ζ δ A a b h ε x lam s α := by
  rw [mem_Z_C2_iff]
  constructor
  · rintro ⟨lam, s, z, α, hfeas⟩
    rw [isZC2Feasible_iff] at hfeas
    obtain ⟨hobj, hGf, hnorm, hlam, hα, hs⟩ := hfeas
    have hz_eq : ∀ i t, z i t = α t • (A t *ᵥ x + a t) ∧
        1 - s i ≤ α t * affineConstraint A a b h t x (ζ i) := by
      intro i t
      have hpt : ∀ ξ : Fin m → ℝ,
          (z i t - α t • (A t *ᵥ x + a t)) ⬝ᵥ ξ ≤
            α t * (b t ⬝ᵥ x + h t) + z i t ⬝ᵥ ζ i + s i - 1 := by
        intro ξ
        have h1 := G_f_add_coe_le_zero_iff.mp (hGf i t) ξ (Set.mem_univ ξ)
        simp only [affineConstraint_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
        linarith
      obtain ⟨hsub0, hC⟩ := forall_dotProduct_le_iff.mp hpt
      have hz : z i t = α t • (A t *ᵥ x + a t) := sub_eq_zero.mp hsub0
      refine ⟨hz, ?_⟩
      rw [hz, smul_dotProduct, smul_eq_mul] at hC
      simp only [affineConstraint_apply]
      linarith
    refine ⟨lam, s, α, ?_⟩
    rw [isExample1Feasible_iff]
    refine ⟨hobj, fun i t ↦ (hz_eq i t).2, ?_, hlam, hα, hs⟩
    intro t
    let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    have hn := hnorm i₀ t
    rw [(hz_eq i₀ t).1, dualNorm_smul, abs_of_nonneg (hα t)] at hn
    exact hn
  · rintro ⟨lam, s, α, hfeas⟩
    rw [isExample1Feasible_iff] at hfeas
    obtain ⟨hobj, h29b, h29c, hlam, hα, hs⟩ := hfeas
    refine ⟨lam, s, fun _ t ↦ α t • (A t *ᵥ x + a t), α, ?_⟩
    rw [isZC2Feasible_iff]
    refine ⟨hobj, ?_, ?_, hlam, hα, hs⟩
    · intro i t
      rw [G_f_add_coe_le_zero_iff]
      intro ξ _
      have hb := h29b i t
      simp only [affineConstraint_apply, smul_dotProduct, smul_eq_mul] at hb ⊢
      linarith
    · intro _ t
      rw [dualNorm_smul, abs_of_nonneg (hα t)]
      exact h29c t

/-- Constant `μ` from Example 1 (eq. (32), `Manuscript.tex` lines 601–602). -/
def example1Mu (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) (t : Fin T) : ℝ :=
  (∑ r : Fin n, |((A t)ᵀ *ᵥ (∑ i : Fin N, ζ i)) r|) +
    a t ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (∑ r : Fin n, |b t r|) + (N : ℝ) * h t

theorem example1Mu_def (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) (t : Fin T) :
    example1Mu A a b h ζ t =
      (∑ r : Fin n, |((A t)ᵀ *ᵥ (∑ i : Fin N, ζ i)) r|) +
        a t ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (∑ r : Fin n, |b t r|) + (N : ℝ) * h t := by
  unfold example1Mu; rfl

@[simp]
theorem example1Mu_apply (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ζ : Fin N → (Fin m → ℝ)) (t : Fin T) :
    example1Mu A a b h ζ t =
      (∑ r : Fin n, |((A t)ᵀ *ᵥ (∑ i : Fin N, ζ i)) r|) +
        a t ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (∑ r : Fin n, |b t r|) + (N : ℝ) * h t :=
  example1Mu_def ..

/-- For any vector `v : Fin n → ℝ` and binary `x ∈ {0, 1}^n`, `v ⬝ᵥ x ≤ ∑ r, |v r|`. -/
private lemma dotProduct_le_l1_of_binary {v x : Fin n → ℝ}
    (hx : ∀ r : Fin n, x r = 0 ∨ x r = 1) :
    v ⬝ᵥ x ≤ ∑ r : Fin n, |v r| := by
  simp only [dotProduct]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rcases hx r with h0 | h1
  · rw [h0, mul_zero]; exact abs_nonneg _
  · rw [h1, mul_one]; exact le_abs_self _

/-- **Example 1 (eqs. (30)–(32) and lower bound on `α_t`)**: for binary `x ∈ {0, 1}^n` feasible
in system (29) under `N ≥ 1`, `δ ≥ 0`, `ε < 1`, inequalities (30), (31), (32) hold, `0 < μ`, and
`(N + N * (lam * δ - ε)) / μ ≤ α t`. -/
theorem example1_lower_bound [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) {ε : ℝ} (hε1 : ε < 1)
    {x : Fin n → ℝ} (hx : ∀ r : Fin n, x r = 0 ∨ x r = 1)
    {lam : ℝ} {s : Fin N → ℝ} {α : Fin T → ℝ}
    (hfeas : IsExample1Feasible e ζ δ A a b h ε x lam s α) (t : Fin T) :
    ((N : ℝ) - ∑ i : Fin N, s i ≤
      α t * ((A t *ᵥ x + a t) ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (b t ⬝ᵥ x) + (N : ℝ) * h t)) ∧
    ((N : ℝ) + (N : ℝ) * (lam * δ - ε) ≤
      α t * ((A t *ᵥ x + a t) ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (b t ⬝ᵥ x) + (N : ℝ) * h t)) ∧
    ((N : ℝ) + (N : ℝ) * (lam * δ - ε) ≤ α t * example1Mu A a b h ζ t) ∧
    0 < example1Mu A a b h ζ t ∧
    ((N : ℝ) + (N : ℝ) * (lam * δ - ε)) / example1Mu A a b h ζ t ≤ α t := by
  rw [isExample1Feasible_iff] at hfeas
  obtain ⟨h29a, h29b, _, hlam, hα, _⟩ := hfeas
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h30 : (N : ℝ) - ∑ i : Fin N, s i ≤
      α t * ((A t *ᵥ x + a t) ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (b t ⬝ᵥ x) + (N : ℝ) * h t) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h29b i t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have hrhs : ∑ i : Fin N, affineConstraint A a b h t x (ζ i) =
        (A t *ᵥ x + a t) ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (b t ⬝ᵥ x) + (N : ℝ) * h t := by
      simp only [affineConstraint_apply, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct_sum]
    rwa [hrhs] at hsum
  have h31 : (N : ℝ) + (N : ℝ) * (lam * δ - ε) ≤
      α t * ((A t *ᵥ x + a t) ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (b t ⬝ᵥ x) + (N : ℝ) * h t) := by
    have hmul := mul_le_mul_of_nonneg_left h29a hN_pos.le
    have hsum_s : (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, s i) = ∑ i : Fin N, s i := by
      rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    rw [mul_add, hsum_s] at hmul
    linarith
  have h32 : (N : ℝ) + (N : ℝ) * (lam * δ - ε) ≤ α t * example1Mu A a b h ζ t := by
    have hAx : (A t *ᵥ x) ⬝ᵥ (∑ i : Fin N, ζ i) = ((A t)ᵀ *ᵥ (∑ i : Fin N, ζ i)) ⬝ᵥ x := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hAx_le : (A t *ᵥ x) ⬝ᵥ (∑ i : Fin N, ζ i) ≤
        ∑ r : Fin n, |((A t)ᵀ *ᵥ (∑ i : Fin N, ζ i)) r| := by
      rw [hAx]; exact dotProduct_le_l1_of_binary hx
    have hbx_le : b t ⬝ᵥ x ≤ ∑ r : Fin n, |b t r| := dotProduct_le_l1_of_binary hx
    have hbound : (A t *ᵥ x + a t) ⬝ᵥ (∑ i : Fin N, ζ i) + (N : ℝ) * (b t ⬝ᵥ x) + (N : ℝ) * h t ≤
        example1Mu A a b h ζ t := by
      rw [example1Mu_apply, add_dotProduct]
      have hNb := mul_le_mul_of_nonneg_left hbx_le hN_pos.le
      linarith
    exact h31.trans (mul_le_mul_of_nonneg_left hbound (hα t))
  have hlhs_pos : 0 < (N : ℝ) + (N : ℝ) * (lam * δ - ε) := by
    have hld : 0 ≤ lam * δ := mul_nonneg hlam hδ
    have h1 : 0 < 1 + (lam * δ - ε) := by linarith
    have h2 : (N : ℝ) + (N : ℝ) * (lam * δ - ε) = (N : ℝ) * (1 + (lam * δ - ε)) := by ring
    rw [h2]
    exact mul_pos hN_pos h1
  have hmu_pos : 0 < example1Mu A a b h ζ t := by
    by_contra hmu_le
    push Not at hmu_le
    have hprod : α t * example1Mu A a b h ζ t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hα t) hmu_le
    linarith
  exact ⟨h30, h31, h32, hmu_pos, (div_le_iff₀ hmu_pos).mpr h32⟩

/-- **Example 1 (upper bound when `A^t x + a^t ≠ 0`)**: for `x ∈ S` with `A^t x + a^t ≠ 0` and
`0 < γ ≤ ‖A^t x + a^t‖_*`, any feasible `(lam, s, α)` of system (29) under `δ > 0` satisfies
`α t ≤ lam / γ ≤ ε / (δ * γ)`. -/
theorem example1_upper_bound_nonzero (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) (ε : ℝ)
    {x : Fin n → ℝ} {lam : ℝ} {s : Fin N → ℝ} {α : Fin T → ℝ}
    (hfeas : IsExample1Feasible e ζ δ A a b h ε x lam s α)
    (t : Fin T) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ dualNorm e (A t *ᵥ x + a t)) :
    α t ≤ lam / γ ∧ lam / γ ≤ ε / (δ * γ) := by
  rw [isExample1Feasible_iff] at hfeas
  obtain ⟨h29a, _, h29c, _, hα, hs⟩ := hfeas
  have havg_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ hs i)
  have hlam_le : lam ≤ ε / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hα_le_lam : α t ≤ lam / γ := by
    rw [le_div_iff₀ hγ_pos]
    have h1 := mul_le_mul_of_nonneg_left hγ_le (hα t)
    linarith [h29c t]
  have hlam_div : lam / γ ≤ ε / (δ * γ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hlam_le hγ_pos.le
  exact ⟨hα_le_lam, hlam_div⟩

/-- **Example 1 (repaired uniform upper bound for all `x ∈ S ⊆ {0, 1}^n`)**: if `M_rep t` bounds
both `ε / (δ * γ t)` (for `x ∈ S` with `A^t x + a^t ≠ 0`) and `1 / (b^t ⬝ᵥ x + h^t)` (for
`x ∈ S` with `A^t x + a^t = 0` and `0 < b^t ⬝ᵥ x + h^t`), then every `x ∈ S ∩ Z_{C_2}` admits a
feasible witness `(lam, s, z, α')` for `Z_{C_2}` with `∀ t, α' t ≤ M_rep t`. -/
theorem example1_repaired_upper_bound [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) {ε : ℝ} (hε1 : ε < 1)
    {S : Set (Fin n → ℝ)} {γ M_rep : Fin T → ℝ}
    (hγ_pos : ∀ t : Fin T, 0 < γ t)
    (hγ_le : ∀ t : Fin T, ∀ x ∈ S, A t *ᵥ x + a t ≠ 0 → γ t ≤ dualNorm e (A t *ᵥ x + a t))
    (hM_nz : ∀ t : Fin T, ε / (δ * γ t) ≤ M_rep t)
    (hM_z : ∀ t : Fin T, ∀ x ∈ S, A t *ᵥ x + a t = 0 → 0 < b t ⬝ᵥ x + h t →
      1 / (b t ⬝ᵥ x + h t) ≤ M_rep t) :
    ∀ x ∈ S, x ∈ Z_C2 e Set.univ ζ δ (affineConstraint A a b h) ε →
      ∃ lam s z α', IsZC2Feasible e Set.univ ζ δ (affineConstraint A a b h) ε x lam s z α' ∧
        ∀ t : Fin T, α' t ≤ M_rep t := by
  classical
  intro x hxS hxC2
  obtain ⟨lam, s, α, hfeas⟩ := (example1_Z_C2_univ_eq e ζ δ A a b h ε x).mp hxC2
  obtain ⟨h29a, h29b, h29c, hlam, hα, hs⟩ := isExample1Feasible_iff.mp hfeas
  have hbh_pos : ∀ t : Fin T, A t *ᵥ x + a t = 0 → 0 < b t ⬝ᵥ x + h t := by
    intro t hzero
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have havg_le : (N : ℝ)⁻¹ * ∑ i : Fin N, s i ≤ ε := by
      have hld : 0 ≤ lam * δ := mul_nonneg hlam hδ.le
      linarith
    have hex_i : ∃ i : Fin N, s i ≤ ε := by
      by_contra hall
      push Not at hall
      have hsum_gt : ∑ _i : Fin N, ε < ∑ i : Fin N, s i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
      have hmul := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hN_pos)
      rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hb0 := h29b i₀ t
    rw [affineConstraint_apply, hzero, zero_dotProduct, zero_add] at hb0
    by_contra hle
    push Not at hle
    have hprod : α t * (b t ⬝ᵥ x + h t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hα t) hle
    linarith
  let α' : Fin T → ℝ := fun t ↦ if A t *ᵥ x + a t = 0 then 1 / (b t ⬝ᵥ x + h t) else α t
  have hfeas' : IsExample1Feasible e ζ δ A a b h ε x lam s α' := by
    rw [isExample1Feasible_iff]
    refine ⟨h29a, ?_, ?_, hlam, ?_, hs⟩
    · intro i t
      dsimp only [α']
      split_ifs with hzero
      · have hpos := hbh_pos t hzero
        rw [affineConstraint_apply, hzero, zero_dotProduct, zero_add, one_div_mul_cancel hpos.ne']
        linarith [hs i]
      · exact h29b i t
    · intro t
      dsimp only [α']
      split_ifs with hzero
      · rw [hzero, dualNorm_zero, mul_zero]; linarith
      · exact h29c t
    · intro t
      dsimp only [α']
      split_ifs with hzero
      · exact div_nonneg zero_le_one (hbh_pos t hzero).le
      · exact hα t
  have hα'_le : ∀ t : Fin T, α' t ≤ M_rep t := by
    intro t
    dsimp only [α']
    split_ifs with hzero
    · exact hM_z t x hxS hzero (hbh_pos t hzero)
    · have hbd := example1_upper_bound_nonzero e ζ hδ A a b h ε hfeas t
        (hγ_pos t) (hγ_le t x hxS hzero)
      exact (hbd.1.trans hbd.2).trans (hM_nz t)
  refine ⟨lam, s, fun _ t ↦ α' t • (A t *ᵥ x + a t), α', ?_, hα'_le⟩
  rw [isZC2Feasible_iff]
  obtain ⟨h29a', h29b', h29c', hlam', hα', hs'⟩ := isExample1Feasible_iff.mp hfeas'
  refine ⟨h29a', ?_, ?_, hlam', hα', hs'⟩
  · intro i t
    rw [G_f_add_coe_le_zero_iff]
    intro ξ _
    have hb := h29b' i t
    simp only [affineConstraint_apply, smul_dotProduct, smul_eq_mul] at hb ⊢
    linarith
  · intro _ t
    rw [dualNorm_smul, abs_of_nonneg (hα' t)]
    exact h29c' t

/-- **Example 1 (repaired exactness in Theorem 3)**: with the repaired upper bound `M_rep`,
`S ∩ Ẑ_{C_2} = S ∩ Z_{C_2}` holds for all binary `x ∈ S ⊆ {0, 1}^n` (including points where
`A^t x + a^t = 0`). -/
theorem example1_repaired_theorem3_exact [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    (ζ : Fin N → (Fin m → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (A : Fin T → Matrix (Fin m) (Fin n) ℝ) (a : Fin T → Fin m → ℝ)
    (b : Fin T → Fin n → ℝ) (h : Fin T → ℝ) {ε : ℝ} (hε1 : ε < 1)
    {S : Set (Fin n → ℝ)}
    (hS_bin : S ⊆ {x : Fin n → ℝ | ∀ r : Fin n, x r = 0 ∨ x r = 1})
    {γ M_rep : Fin T → ℝ}
    (hγ_pos : ∀ t : Fin T, 0 < γ t)
    (hγ_le : ∀ t : Fin T, ∀ x ∈ S, A t *ᵥ x + a t ≠ 0 → γ t ≤ dualNorm e (A t *ᵥ x + a t))
    (hM_nz : ∀ t : Fin T, ε / (δ * γ t) ≤ M_rep t)
    (hM_z : ∀ t : Fin T, ∀ x ∈ S, A t *ᵥ x + a t = 0 → 0 < b t ⬝ᵥ x + h t →
      1 / (b t ⬝ᵥ x + h t) ≤ M_rep t) :
    S ∩ Z_C2_hat e Set.univ ζ δ A a b h M_rep ε =
      S ∩ Z_C2 e Set.univ ζ δ (affineConstraint A a b h) ε :=
  theorem3_binary_eq e Set.univ ζ δ A a b h M_rep ε hS_bin
    (example1_repaired_upper_bound e ζ hδ A a b h hε1 hγ_pos hγ_le hM_nz hM_z)

end Example1

end Papers.arxiv_2103_04790
