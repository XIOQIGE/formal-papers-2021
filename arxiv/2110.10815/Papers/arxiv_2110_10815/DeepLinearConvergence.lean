module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10815.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence Analysis of Deep Linear Feedback Alignment (`L` Layers)

Global existence, uniqueness, inductive power-law conservation, scalar ODE reduction, strict
monotonicity, and global convergence for the `L`-layer continuous scalar Feedback Alignment (FA)
system from `arXiv:2110.10815v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_10815.faLayerConst_pos`,
  `Papers.arxiv_2110_10815.layerInitCoeff_pos`,
  `Papers.arxiv_2110_10815.layerProdConst_pos`,
  `Papers.arxiv_2110_10815.layerInitCoeff_depends_prefix`: positivity and prefix-dependence of
  the deterministic power-law layer constants.
- `Papers.arxiv_2110_10815.multiLayerFA_power_law_reduction`,
  `Papers.arxiv_2110_10815.multiLayerFA_of_reduced_sol`: equivalence between power-law
  initialized solutions of `isMultiLayerFASol` and solutions of the reduced degree-`(2^L - 1)`
  scalar ODE `θ₁' = d₁ (λ - 𝔎 θ₁^{2^L - 1})`.
- `Papers.arxiv_2110_10815.multiLayerRoot`,
  `Papers.arxiv_2110_10815.multiLayerRoot_spec`,
  `Papers.arxiv_2110_10815.multiLayerRoot_unique`: signed real `(2^L - 1)`-th root equilibrium
  `r = (λ / 𝔎)^{1 / (2^L - 1)}` for arbitrary `λ ∈ ℝ`.
- `Papers.arxiv_2110_10815.multiLayerFA_unique_on_Ici`,
  `Papers.arxiv_2110_10815.multiLayer_theta1_monotone`,
  `Papers.arxiv_2110_10815.fa_conv_multiLayer_detailed`,
  `Papers.arxiv_2110_10815.fa_conv_Llayers`,
  `Papers.arxiv_2110_10815.fa_conv_Llayers_fig4_witness`: general `L`-dimensional ODE
  uniqueness, monotonicity of `θ₁(t)`, global existence and convergence `∏_ℓ θ_ℓ(t) → λ` for all
  `L ≥ 1`, `d_ℓ > 0`, `λ ∈ ℝ`, `θ₀ ∈ ℝ`, and concrete 3-layer witness (`d = ![2, 5/2]`, `λ = 1`,
  `θ₀ = -1`).

## Source correspondence

- `highdim.tex` (`arXiv:2110.10815v1`, ``,
  ``, ``): `layerInitCoeff_depends_prefix`,
  `fa_conv_Llayers`.
- `app_FAconv_layers.tex` (`arXiv:2110.10815v1`,
  ``–``, ``, ``):
  `multiLayerFA_power_law_reduction`, `multiLayerFA_of_reduced_sol`, `multiLayerRoot`,
  `multiLayer_theta1_monotone`, `fa_conv_multiLayer_detailed`, `fa_conv_Llayers_fig4_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10815

open Filter Real Set Topology
open scoped BigOperators

/-! ### 1. Positivity and Prefix Structure of Power-Law Layer Constants -/

/-- Positivity of the extended Feedback Alignment layer constant `faLayerConst d ℓ` across all
layers whenever the hidden-layer Feedback Alignment constants `d i` are positive. -/
theorem faLayerConst_pos {L : ℕ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (ℓ : Fin L) :
    0 < faLayerConst d ℓ := by
  by_cases h : ℓ.val < L - 1
  · rw [faLayerConst_of_lt d ℓ h]
    exact hd ⟨ℓ.val, h⟩
  · rw [faLayerConst_last d ℓ h]
    exact zero_lt_one

/-- Positivity of the deterministic power-law initialization coefficient `layerInitCoeff d ℓ`
for every layer `ℓ : Fin L` whenever all hidden-layer constants `d i` are positive. -/
theorem layerInitCoeff_pos {L : ℕ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (ℓ : Fin L) :
    0 < layerInitCoeff d ℓ := by
  rcases ℓ with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [layerInitCoeff_zero]
      exact zero_lt_one
    | succ k =>
      rw [layerInitCoeff_succ]
      exact mul_pos
        (div_pos (faLayerConst_pos hd ⟨k + 1, hk⟩)
          (mul_pos (by positivity) (faLayerConst_pos hd ⟨0, by omega⟩)))
        (Finset.prod_pos fun j hj ↦ ih j.val (Finset.mem_filter.mp hj).2 j.isLt)

/-- Positivity of the effective product constant `layerProdConst d = ∏_ℓ layerInitCoeff d ℓ`
whenever all hidden-layer Feedback Alignment constants `d i` are positive. -/
theorem layerProdConst_pos {L : ℕ} {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) :
    0 < layerProdConst d := by
  rw [layerProdConst_def]
  exact Finset.prod_pos fun ℓ _ ↦ layerInitCoeff_pos hd ℓ

/-- The `ℓ`-th power-law initialization coefficient `layerInitCoeff d ℓ` depends only on the
extended Feedback Alignment constants `faLayerConst d j` for layers `j ≤ ℓ`. -/
theorem layerInitCoeff_depends_prefix {L : ℕ} {d₁ d₂ : Fin (L - 1) → ℝ} (ℓ : Fin L)
    (h : ∀ j : Fin L, j ≤ ℓ → faLayerConst d₁ j = faLayerConst d₂ j) :
    layerInitCoeff d₁ ℓ = layerInitCoeff d₂ ℓ := by
  rcases ℓ with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp [layerInitCoeff_zero]
    | succ k =>
      have h0le : (⟨0, by omega⟩ : Fin L) ≤ ⟨k + 1, hk⟩ := Nat.zero_le _
      rw [layerInitCoeff_succ, layerInitCoeff_succ, h ⟨k + 1, hk⟩ le_rfl, h ⟨0, by omega⟩ h0le]
      refine congrArg
        ((faLayerConst d₂ ⟨k + 1, hk⟩ / ((2 : ℝ) ^ (k + 1) * faLayerConst d₂ ⟨0, by omega⟩)) * ·)
        (Finset.prod_congr rfl fun j hj ↦ ?_)
      have hjlt : j < ⟨k + 1, hk⟩ := (Finset.mem_filter.mp hj).2
      exact ih j.val hjlt j.isLt fun m hm ↦ h m (hm.trans hjlt.le)

/-! ### 2. Inductive Conservation and Power-Law ODE Reduction -/

private lemma const_on_Ici {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), f t = f 0 := by
  have hfc : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hi : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt f 0 (interior (Ici 0)) t :=
    fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset
  exact fun t ht ↦ le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hfc hi (fun _ _ ↦ le_rfl)
      self_mem_Ici ht ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hfc hi (fun _ _ ↦ le_rfl)
      self_mem_Ici ht ht)

private lemma filter_lt_zero_eq_empty {L : ℕ} (hL : 0 < L) :
    Finset.univ.filter (· < (⟨0, hL⟩ : Fin L)) = ∅ := by
  ext x
  simp [Fin.lt_def]

private lemma sum_two_pow_range (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have := Nat.one_le_pow k 2 (by decide)
    omega

private lemma sum_two_pow_filter_lt {L : ℕ} (ℓ : Fin L) :
    ∑ j ∈ Finset.univ.filter (· < ℓ), 2 ^ j.val = 2 ^ ℓ.val - 1 := by
  have hbij : (∑ j ∈ Finset.univ.filter (· < ℓ), 2 ^ j.val) =
      ∑ i ∈ Finset.range ℓ.val, 2 ^ i :=
    Finset.sum_bij (fun j _ ↦ j.val)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ hxy ↦ Fin.ext hxy)
      (fun i hi ↦ ⟨⟨i, Nat.lt_trans (Finset.mem_range.mp hi) ℓ.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_two_pow_range]

private lemma sum_two_pow_fin (L : ℕ) :
    ∑ ℓ : Fin L, 2 ^ ℓ.val = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    have := Nat.one_le_pow L 2 (by decide)
    omega

private lemma power_law_prefix_prod {L : ℕ} (d : Fin (L - 1) → ℝ) (x : ℝ) (ℓ : Fin L) :
    (∏ j ∈ Finset.univ.filter (· < ℓ), layerInitCoeff d j * x ^ (2 ^ j.val)) =
      (∏ j ∈ Finset.univ.filter (· < ℓ), layerInitCoeff d j) * x ^ (2 ^ ℓ.val - 1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_two_pow_filter_lt]

private lemma power_law_full_prod {L : ℕ} (d : Fin (L - 1) → ℝ) (x : ℝ) :
    (∏ ℓ : Fin L, layerInitCoeff d ℓ * x ^ (2 ^ ℓ.val)) =
      layerProdConst d * x ^ (2 ^ L - 1) := by
  rw [Finset.prod_mul_distrib, ← layerProdConst_def, Finset.prod_pow_eq_pow_sum, sum_two_pow_fin]

private lemma power_law_succ_deriv_eq {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (k : ℕ) (hk : k + 1 < L) (err x : ℝ) :
    layerInitCoeff d ⟨k + 1, hk⟩ *
        (((2 ^ (k + 1) : ℕ) : ℝ) * x ^ (2 ^ (k + 1) - 1) * (faLayerConst d ⟨0, hL⟩ * err)) =
      faLayerConst d ⟨k + 1, hk⟩ * err *
        ((∏ j ∈ Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L)), layerInitCoeff d j) *
          x ^ (2 ^ (k + 1) - 1)) := by
  have hd0 : faLayerConst d ⟨0, hL⟩ ≠ 0 := (faLayerConst_pos hd ⟨0, hL⟩).ne'
  have hpow2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have h0eq : (⟨0, by omega⟩ : Fin L) = ⟨0, hL⟩ := rfl
  rw [layerInitCoeff_succ d k hk, h0eq, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hd0, hpow2]

/-- Inductive conservation and scalar ODE reduction for `L`-layer Feedback Alignment: along any
solution `θ` of `isMultiLayerFASol d lam θ` initialized on the deterministic power-law manifold
`θ ℓ 0 = layerInitCoeff d ℓ * (θ 0 0)^{2^ℓ}`, the power-law relation persists for all `t ≥ 0`,
`∏_ℓ θ_ℓ(t) = 𝔎 θ₁(t)^{2^L - 1}`, and `θ₁` solves `θ₁' = d₁ (λ - 𝔎 θ₁^{2^L - 1})` on `[0, ∞)`. -/
theorem multiLayerFA_power_law_reduction {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam : ℝ} {θ : Fin L → ℝ → ℝ}
    (hsol : isMultiLayerFASol d lam θ)
    (hinit : ∀ ℓ : Fin L, θ ℓ 0 = layerInitCoeff d ℓ * (θ ⟨0, hL⟩ 0) ^ (2 ^ ℓ.val)) :
    (∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
      θ ℓ t = layerInitCoeff d ℓ * (θ ⟨0, hL⟩ t) ^ (2 ^ ℓ.val)) ∧
    (∀ t ∈ Ici (0 : ℝ),
      ∏ ℓ : Fin L, θ ℓ t = layerProdConst d * (θ ⟨0, hL⟩ t) ^ (2 ^ L - 1)) ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (θ ⟨0, hL⟩)
        (faLayerConst d ⟨0, hL⟩ * (lam - layerProdConst d * (θ ⟨0, hL⟩ t) ^ (2 ^ L - 1)))
        (Ici 0) t) := by
  rw [isMultiLayerFASol_def] at hsol
  have hθ0_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (θ ⟨0, hL⟩)
        (faLayerConst d ⟨0, hL⟩ * (lam - ∏ j : Fin L, θ j t)) (Ici 0) t := fun t ht ↦ by
    refine (hsol t ht ⟨0, hL⟩).congr_deriv ?_
    rw [filter_lt_zero_eq_empty hL, Finset.prod_empty, mul_one]
  have h_layer : ∀ ℓ : Fin L, ∀ t ∈ Ici (0 : ℝ),
      θ ℓ t = layerInitCoeff d ℓ * (θ ⟨0, hL⟩ t) ^ (2 ^ ℓ.val) := by
    intro ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro t _
        have h0eq : (⟨0, hk⟩ : Fin L) = ⟨0, hL⟩ := rfl
        rw [h0eq, layerInitCoeff_zero]
        ring
      | succ k =>
        have hconst := const_on_Ici (f := fun τ ↦
            θ ⟨k + 1, hk⟩ τ - layerInitCoeff d ⟨k + 1, hk⟩ * (θ ⟨0, hL⟩ τ) ^ (2 ^ (k + 1)))
          fun t ht ↦ by
            have hpow : HasDerivWithinAt
                (fun τ ↦ layerInitCoeff d ⟨k + 1, hk⟩ * (θ ⟨0, hL⟩ τ) ^ (2 ^ (k + 1)))
                (faLayerConst d ⟨k + 1, hk⟩ * (lam - ∏ j : Fin L, θ j t) *
                  ∏ j ∈ Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L)), θ j t)
                (Ici 0) t := by
              refine (((hθ0_deriv t ht).pow (2 ^ (k + 1))).const_mul
                (layerInitCoeff d ⟨k + 1, hk⟩)).congr_deriv ?_
              have hpref : (∏ j ∈ Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L)), θ j t) =
                  (∏ j ∈ Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L)), layerInitCoeff d j) *
                    (θ ⟨0, hL⟩ t) ^ (2 ^ (k + 1) - 1) := by
                rw [Finset.prod_congr rfl fun j hj ↦
                  ih j.val (Finset.mem_filter.mp hj).2 j.isLt t ht]
                exact power_law_prefix_prod d (θ ⟨0, hL⟩ t) ⟨k + 1, hk⟩
              rw [hpref]
              exact power_law_succ_deriv_eq hL hd k hk (lam - ∏ j : Fin L, θ j t) (θ ⟨0, hL⟩ t)
            exact ((hsol t ht ⟨k + 1, hk⟩).sub hpow).congr_deriv (sub_self _)
        intro t ht
        have ht0 := hconst t ht
        rw [hinit ⟨k + 1, hk⟩, sub_self] at ht0
        linarith
  have h_prod : ∀ t ∈ Ici (0 : ℝ),
      ∏ ℓ : Fin L, θ ℓ t = layerProdConst d * (θ ⟨0, hL⟩ t) ^ (2 ^ L - 1) := fun t ht ↦ by
    rw [Finset.prod_congr rfl fun ℓ _ ↦ h_layer ℓ t ht]
    exact power_law_full_prod d (θ ⟨0, hL⟩ t)
  refine ⟨fun t ht ℓ ↦ h_layer ℓ t ht, h_prod, fun t ht ↦ ?_⟩
  exact (hθ0_deriv t ht).congr_deriv (by rw [h_prod t ht])

/-- Converse lifting principle: any scalar trajectory `θ₀_traj` solving the reduced ODE
`θ₀_traj' = d₁ (λ - 𝔎 θ₀_traj^{2^L - 1})` on `[0, ∞)` lifts via
`θ ℓ t = layerInitCoeff d ℓ * (θ₀_traj t)^{2^ℓ}` to a solution of `isMultiLayerFASol d lam`. -/
theorem multiLayerFA_of_reduced_sol {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam : ℝ} {θ₀_traj : ℝ → ℝ}
    (hred : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt θ₀_traj
        (faLayerConst d ⟨0, hL⟩ * (lam - layerProdConst d * (θ₀_traj t) ^ (2 ^ L - 1)))
        (Ici 0) t) :
    isMultiLayerFASol d lam (fun ℓ t ↦ layerInitCoeff d ℓ * (θ₀_traj t) ^ (2 ^ ℓ.val)) := by
  rw [isMultiLayerFASol_def]
  intro t ht ⟨k, hk⟩
  have hprod : (∏ j : Fin L, layerInitCoeff d j * (θ₀_traj t) ^ (2 ^ j.val)) =
      layerProdConst d * (θ₀_traj t) ^ (2 ^ L - 1) :=
    power_law_full_prod d (θ₀_traj t)
  cases k with
  | zero =>
    have h0eq : (⟨0, hk⟩ : Fin L) = ⟨0, hL⟩ := rfl
    rw [h0eq, filter_lt_zero_eq_empty hL, Finset.prod_empty, mul_one, hprod]
    have hfun : (fun τ ↦ layerInitCoeff d ⟨0, hL⟩ * (θ₀_traj τ) ^ (2 ^ (0 : ℕ))) = θ₀_traj := by
      ext τ
      rw [layerInitCoeff_zero]
      ring
    rw [hfun]
    exact hred t ht
  | succ k =>
    rw [hprod, power_law_prefix_prod d (θ₀_traj t) ⟨k + 1, hk⟩]
    refine (((hred t ht).pow (2 ^ (k + 1))).const_mul
      (layerInitCoeff d ⟨k + 1, hk⟩)).congr_deriv ?_
    exact power_law_succ_deriv_eq hL hd k hk
      (lam - layerProdConst d * (θ₀_traj t) ^ (2 ^ L - 1)) (θ₀_traj t)

/-! ### 3. Unique Equilibrium Root `r = (λ / 𝔎)^{1 / (2^L - 1)}` for General `λ ∈ ℝ` -/

private lemma odd_two_pow_sub_one {L : ℕ} (hL : 0 < L) : Odd (2 ^ L - 1) := by
  have h1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow (L - 1) 2 (by decide)
  have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hL]
  exact ⟨2 ^ (L - 1) - 1, by omega⟩

/-- Unique real equilibrium root `r = \mathrm{sgn}(λ) (|λ| / 𝔎)^{1 / (2^L - 1)}` of the reduced
`L`-layer Feedback Alignment polynomial `λ - 𝔎 x^{2^L - 1}` for any `λ ∈ ℝ`. -/
noncomputable def multiLayerRoot {L : ℕ} (d : Fin (L - 1) → ℝ) (lam : ℝ) : ℝ :=
  (if 0 ≤ lam then 1 else -1) *
    (|lam| / layerProdConst d) ^ ((1 : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))

lemma multiLayerRoot_def {L : ℕ} (d : Fin (L - 1) → ℝ) (lam : ℝ) :
    multiLayerRoot d lam =
      (if 0 ≤ lam then 1 else -1) *
        (|lam| / layerProdConst d) ^ ((1 : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) := rfl

/-- The equilibrium root `multiLayerRoot d lam` satisfies `𝔎 * r ^ (2^L - 1) = λ` for every
`L > 0`, positive hidden-layer constants `d`, and arbitrary `λ ∈ ℝ`. -/
theorem multiLayerRoot_spec {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (lam : ℝ) :
    layerProdConst d * (multiLayerRoot d lam) ^ (2 ^ L - 1) = lam := by
  have hK : 0 < layerProdConst d := layerProdConst_pos hd
  set γ : ℕ := 2 ^ L - 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have h2 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hγR : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hγ_pos.ne'
  have hu : 0 ≤ |lam| / layerProdConst d := div_nonneg (abs_nonneg lam) hK.le
  have hrpow : ((|lam| / layerProdConst d) ^ ((1 : ℝ) / (γ : ℝ))) ^ γ =
      |lam| / layerProdConst d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, one_div_mul_cancel hγR, Real.rpow_one]
  rw [multiLayerRoot_def, mul_pow, hrpow]
  split_ifs with hlam
  · rw [one_pow, one_mul, abs_of_nonneg hlam, mul_div_cancel₀ _ hK.ne']
  · rcases odd_two_pow_sub_one hL with ⟨m, hm⟩
    have hneg1 : (-1 : ℝ) ^ γ = -1 := by
      change (-1 : ℝ) ^ (2 ^ L - 1) = -1
      rw [hm, pow_add, pow_mul]
      norm_num
    rw [hneg1, abs_of_neg (lt_of_not_ge hlam)]
    field_simp [hK.ne']

/-- Uniqueness of the real root of `𝔎 * x ^ (2^L - 1) = λ` for `L > 0` and positive `d`, proved
via strict monotonicity of odd degree powers `x ↦ x ^ (2^L - 1)`. -/
theorem multiLayerRoot_unique {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam x : ℝ} :
    layerProdConst d * x ^ (2 ^ L - 1) = lam ↔ x = multiLayerRoot d lam := by
  constructor
  · intro hx
    have hK : layerProdConst d ≠ 0 := (layerProdConst_pos hd).ne'
    have hpow : x ^ (2 ^ L - 1) = (multiLayerRoot d lam) ^ (2 ^ L - 1) :=
      mul_left_cancel₀ hK (hx.trans (multiLayerRoot_spec hL hd lam).symm)
    exact (odd_two_pow_sub_one hL).strictMono_pow.injective hpow
  · rintro rfl
    exact multiLayerRoot_spec hL hd lam

/-! ### 4. Global Existence, Uniqueness, Monotonicity, and Convergence Theorems -/

private noncomputable def multiLayerDrift {L : ℕ} (d : Fin (L - 1) → ℝ) (lam : ℝ)
    (x : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  faLayerConst d ℓ * (lam - ∏ j : Fin L, x j) * ∏ j ∈ Finset.univ.filter (· < ℓ), x j

private lemma prod_abs_le_pow {α : Type*} (s : Finset α) {x : α → ℝ} {M : ℝ}
    (hM : 1 ≤ M) (hx : ∀ j, |x j| ≤ M) :
    |∏ j ∈ s, x j| ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, abs_mul, pow_succ']
    exact mul_le_mul (hx a) ih (abs_nonneg _) (by linarith)

private lemma prod_sub_prod_le {L : ℕ} (s : Finset (Fin L)) {x y : Fin L → ℝ} {M : ℝ}
    (hM : 1 ≤ M) (hx : ∀ j, |x j| ≤ M) (hy : ∀ j, |y j| ≤ M) :
    |(∏ j ∈ s, x j) - ∏ j ∈ s, y j| ≤ (s.card : ℝ) * M ^ s.card * dist x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : x a * (∏ j ∈ s, x j) - y a * (∏ j ∈ s, y j) =
        x a * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) + (∏ j ∈ s, y j) * (x a - y a) := by ring
    rw [hsplit]
    have h1 : |x a * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j)| ≤
        (s.card : ℝ) * M ^ (s.card + 1) * dist x y := by
      rw [abs_mul, pow_succ']
      calc |x a| * |(∏ j ∈ s, x j) - ∏ j ∈ s, y j|
          ≤ M * ((s.card : ℝ) * M ^ s.card * dist x y) :=
            mul_le_mul (hx a) ih (abs_nonneg _) (by linarith)
        _ = (s.card : ℝ) * (M * M ^ s.card) * dist x y := by ring
    have h2 : |(∏ j ∈ s, y j) * (x a - y a)| ≤ M ^ (s.card + 1) * dist x y := by
      rw [abs_mul, ← Real.dist_eq]
      have hpy : |∏ j ∈ s, y j| ≤ M ^ (s.card + 1) :=
        (prod_abs_le_pow s hM hy).trans (pow_le_pow_right₀ hM (Nat.le_succ _))
      exact mul_le_mul hpy (dist_le_pi_dist x y a) dist_nonneg (by positivity)
    calc |x a * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) + (∏ j ∈ s, y j) * (x a - y a)|
        ≤ |x a * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j)| + |(∏ j ∈ s, y j) * (x a - y a)| :=
          abs_add_le _ _
      _ ≤ (s.card : ℝ) * M ^ (s.card + 1) * dist x y + M ^ (s.card + 1) * dist x y :=
          add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * dist x y := by push_cast; ring

private lemma faLayerConst_abs_le {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) :
    |faLayerConst d ℓ| ≤ 1 + ∑ i : Fin (L - 1), |d i| := by
  have hsum_nn : 0 ≤ ∑ i : Fin (L - 1), |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases h : ℓ.val < L - 1
  · rw [faLayerConst_of_lt d ℓ h]
    have hmem : |d ⟨ℓ.val, h⟩| ≤ ∑ i : Fin (L - 1), |d i| :=
      Finset.single_le_sum (f := fun i ↦ |d i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (⟨ℓ.val, h⟩ : Fin (L - 1)))
    linarith
  · rw [faLayerConst_last d ℓ h, abs_one]
    linarith

private lemma multiLayerDrift_lip {L : ℕ} (d : Fin (L - 1) → ℝ) (lam M : ℝ) (hM : 1 ≤ M) :
    LipschitzOnWith
      (Real.toNNReal ((1 + ∑ i : Fin (L - 1), |d i|) *
        ((|lam| + 2 * M ^ L) * ((L : ℝ) * M ^ L))))
      (multiLayerDrift d lam) (Metric.closedBall 0 M) := by
  set Cd := 1 + ∑ i : Fin (L - 1), |d i|
  set K := Cd * ((|lam| + 2 * M ^ L) * ((L : ℝ) * M ^ L))
  have hCd_nn : 0 ≤ Cd := by
    have hsum : 0 ≤ ∑ i : Fin (L - 1), |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Cd]
    linarith
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal K hK_nn]
  have hxM : ∀ j : Fin L, |x j| ≤ M := fun j ↦ by
    have hxj : ‖x j‖ ≤ ‖x‖ := norm_le_pi_norm x j
    have hxb : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simpa [Real.norm_eq_abs] using hxj.trans hxb
  have hyM : ∀ j : Fin L, |y j| ≤ M := fun j ↦ by
    have hyj : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
    have hyb : ‖y‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    simpa [Real.norm_eq_abs] using hyj.trans hyb
  refine (dist_pi_le_iff (mul_nonneg hK_nn dist_nonneg)).mpr fun ℓ ↦ ?_
  rw [Real.dist_eq]
  let S := Finset.univ.filter (· < ℓ)
  have hScard : S.card ≤ L := (Finset.card_le_univ S).trans_eq (Fintype.card_fin L)
  have hPx : |∏ j : Fin L, x j| ≤ M ^ L := by
    simpa [Fintype.card_fin] using prod_abs_le_pow Finset.univ hM hxM
  have hPdiff : |(∏ j : Fin L, x j) - ∏ j : Fin L, y j| ≤ (L : ℝ) * M ^ L * dist x y := by
    simpa [Fintype.card_fin] using prod_sub_prod_le Finset.univ hM hxM hyM
  have hQy : |∏ j ∈ S, y j| ≤ M ^ L :=
    (prod_abs_le_pow S hM hyM).trans (pow_le_pow_right₀ hM hScard)
  have hQdiff : |(∏ j ∈ S, x j) - ∏ j ∈ S, y j| ≤ (L : ℝ) * M ^ L * dist x y := by
    have h1 := prod_sub_prod_le S hM hxM hyM
    have h2 : (S.card : ℝ) * M ^ S.card ≤ (L : ℝ) * M ^ L :=
      mul_le_mul (by exact_mod_cast hScard) (pow_le_pow_right₀ hM hScard)
        (by positivity) (Nat.cast_nonneg L)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
  have hsplit : multiLayerDrift d lam x ℓ - multiLayerDrift d lam y ℓ =
      faLayerConst d ℓ *
        ((lam - ∏ j : Fin L, x j) * ((∏ j ∈ S, x j) - ∏ j ∈ S, y j) -
          ((∏ j : Fin L, x j) - ∏ j : Fin L, y j) * ∏ j ∈ S, y j) := by
    dsimp only [multiLayerDrift, S]
    ring
  rw [hsplit, abs_mul]
  have hlamP : |lam - ∏ j : Fin L, x j| ≤ |lam| + M ^ L :=
    (abs_sub _ _).trans (by gcongr)
  have dinner :
      |(lam - ∏ j : Fin L, x j) * ((∏ j ∈ S, x j) - ∏ j ∈ S, y j) -
          ((∏ j : Fin L, x j) - ∏ j : Fin L, y j) * ∏ j ∈ S, y j| ≤
        (|lam| + 2 * M ^ L) * ((L : ℝ) * M ^ L) * dist x y := by
    calc |(lam - ∏ j : Fin L, x j) * ((∏ j ∈ S, x j) - ∏ j ∈ S, y j) -
            ((∏ j : Fin L, x j) - ∏ j : Fin L, y j) * ∏ j ∈ S, y j|
        ≤ |lam - ∏ j : Fin L, x j| * |(∏ j ∈ S, x j) - ∏ j ∈ S, y j| +
            |(∏ j : Fin L, x j) - ∏ j : Fin L, y j| * |∏ j ∈ S, y j| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_sub _ _
      _ ≤ (|lam| + M ^ L) * ((L : ℝ) * M ^ L * dist x y) +
            ((L : ℝ) * M ^ L * dist x y) * M ^ L :=
          add_le_add (mul_le_mul hlamP hQdiff (abs_nonneg _) (by positivity))
            (mul_le_mul hPdiff hQy (abs_nonneg _) (by positivity))
      _ = (|lam| + 2 * M ^ L) * ((L : ℝ) * M ^ L) * dist x y := by ring
  calc |faLayerConst d ℓ| *
          |(lam - ∏ j : Fin L, x j) * ((∏ j ∈ S, x j) - ∏ j ∈ S, y j) -
            ((∏ j : Fin L, x j) - ∏ j : Fin L, y j) * ∏ j ∈ S, y j|
      ≤ Cd * ((|lam| + 2 * M ^ L) * ((L : ℝ) * M ^ L) * dist x y) :=
        mul_le_mul (faLayerConst_abs_le d ℓ) dinner (abs_nonneg _) hCd_nn
    _ = K * dist x y := by dsimp only [K]; ring

/-- General uniqueness on `[0, ∞)` of solutions to the `L`-layer Feedback Alignment ODE system
given identical initial layer weights at `t = 0`. -/
theorem multiLayerFA_unique_on_Ici {L : ℕ} {d : Fin (L - 1) → ℝ} {lam : ℝ}
    {θ φ : Fin L → ℝ → ℝ}
    (hθ : isMultiLayerFASol d lam θ) (hφ : isMultiLayerFASol d lam φ)
    (h0 : ∀ ℓ : Fin L, θ ℓ 0 = φ ℓ 0) :
    ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L, θ ℓ t = φ ℓ t := by
  rw [isMultiLayerFASol_def] at hθ hφ
  let Φ : ℝ → Fin L → ℝ := fun t ℓ ↦ θ ℓ t
  let Ψ : ℝ → Fin L → ℝ := fun t ℓ ↦ φ ℓ t
  intro t ht
  have hΦd : ∀ τ ∈ Icc 0 t, HasDerivWithinAt Φ (multiLayerDrift d lam (Φ τ)) (Icc 0 t) τ :=
    fun τ hτ ↦ hasDerivWithinAt_pi.mpr fun ℓ ↦ (hθ τ hτ.1 ℓ).mono Icc_subset_Ici_self
  have hΨd : ∀ τ ∈ Icc 0 t, HasDerivWithinAt Ψ (multiLayerDrift d lam (Ψ τ)) (Icc 0 t) τ :=
    fun τ hτ ↦ hasDerivWithinAt_pi.mpr fun ℓ ↦ (hφ τ hτ.1 ℓ).mono Icc_subset_Ici_self
  have hΦc : ContinuousOn Φ (Icc 0 t) := fun τ hτ ↦ (hΦd τ hτ).continuousWithinAt
  have hΨc : ContinuousOn Ψ (Icc 0 t) := fun τ hτ ↦ (hΨd τ hτ).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦc
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨc
  set M := max (max M₁ M₂) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have heq : EqOn Φ Ψ (Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ multiLayerDrift d lam)
      (s := fun _ ↦ Metric.closedBall (0 : Fin L → ℝ) M)
      (fun _ _ ↦ multiLayerDrift_lip d lam M hM1)
      hΦc (fun τ hτ ↦ (hΦd τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)))
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hM₁ τ (Ico_subset_Icc_self hτ)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      hΨc (fun τ hτ ↦ (hΨd τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)))
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hM₂ τ (Ico_subset_Icc_self hτ)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (funext h0)
  exact congr_fun (heq ⟨ht, le_rfl⟩)

private noncomputable def reducedMultiDrift {L : ℕ} (hL : 0 < L) (d : Fin (L - 1) → ℝ)
    (lam x : ℝ) : ℝ :=
  faLayerConst d ⟨0, hL⟩ * (lam - layerProdConst d * x ^ (2 ^ L - 1))

private lemma continuous_reducedMultiDrift {L : ℕ} (hL : 0 < L) (d : Fin (L - 1) → ℝ)
    (lam : ℝ) : Continuous (reducedMultiDrift hL d lam) := by
  unfold reducedMultiDrift
  fun_prop

private lemma pow_sub_pow_abs_le (m : ℕ) {M x y : ℝ} (hM : 1 ≤ M)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x ^ m - y ^ m| ≤ (m : ℝ) * M ^ m * |x - y| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + y ^ m * (x - y) := by ring
    rw [hsplit]
    have h1 : |x * (x ^ m - y ^ m)| ≤ (m : ℝ) * M ^ (m + 1) * |x - y| := by
      rw [abs_mul, pow_succ']
      calc |x| * |x ^ m - y ^ m|
          ≤ M * ((m : ℝ) * M ^ m * |x - y|) := mul_le_mul hx ih (abs_nonneg _) (by linarith)
        _ = (m : ℝ) * (M * M ^ m) * |x - y| := by ring
    have h2 : |y ^ m * (x - y)| ≤ M ^ (m + 1) * |x - y| := by
      rw [abs_mul, abs_pow]
      have hym : |y| ^ m ≤ M ^ (m + 1) :=
        (pow_le_pow_left₀ (abs_nonneg y) hy m).trans (pow_le_pow_right₀ hM (Nat.le_succ m))
      exact mul_le_mul_of_nonneg_right hym (abs_nonneg _)
    calc |x * (x ^ m - y ^ m) + y ^ m * (x - y)|
        ≤ |x * (x ^ m - y ^ m)| + |y ^ m * (x - y)| := abs_add_le _ _
      _ ≤ (m : ℝ) * M ^ (m + 1) * |x - y| + M ^ (m + 1) * |x - y| := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * |x - y| := by push_cast; ring

private lemma reducedMultiDrift_lip {L : ℕ} (hL : 0 < L) (d : Fin (L - 1) → ℝ) (lam R : ℝ) :
    LipschitzOnWith
      (Real.toNNReal (|faLayerConst d ⟨0, hL⟩ * layerProdConst d| *
        ((2 ^ L - 1 : ℕ) : ℝ) * (max R 1) ^ (2 ^ L - 1)))
      (reducedMultiDrift hL d lam) (Icc (-R) R) := by
  set M := max R 1
  have hM1 : 1 ≤ M := le_max_right _ _
  set K := |faLayerConst d ⟨0, hL⟩ * layerProdConst d| * ((2 ^ L - 1 : ℕ) : ℝ) * M ^ (2 ^ L - 1)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal K hK_nn, Real.dist_eq, Real.dist_eq,
    reducedMultiDrift, reducedMultiDrift,
    show faLayerConst d ⟨0, hL⟩ * (lam - layerProdConst d * x ^ (2 ^ L - 1)) -
        faLayerConst d ⟨0, hL⟩ * (lam - layerProdConst d * y ^ (2 ^ L - 1)) =
      -(faLayerConst d ⟨0, hL⟩ * layerProdConst d) * (x ^ (2 ^ L - 1) - y ^ (2 ^ L - 1)) by ring,
    abs_mul, abs_neg]
  have hxM : |x| ≤ M := (abs_le.mpr hx).trans (le_max_left R 1)
  have hyM : |y| ≤ M := (abs_le.mpr hy).trans (le_max_left R 1)
  calc |faLayerConst d ⟨0, hL⟩ * layerProdConst d| * |x ^ (2 ^ L - 1) - y ^ (2 ^ L - 1)|
      ≤ |faLayerConst d ⟨0, hL⟩ * layerProdConst d| *
          (((2 ^ L - 1 : ℕ) : ℝ) * M ^ (2 ^ L - 1) * |x - y|) :=
        mul_le_mul_of_nonneg_left (pow_sub_pow_abs_le (2 ^ L - 1) hM1 hxM hyM) (abs_nonneg _)
    _ = K * |x - y| := by dsimp only [K]; ring

private lemma reducedMultiDrift_root {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (lam : ℝ) :
    reducedMultiDrift hL d lam (multiLayerRoot d lam) = 0 := by
  rw [reducedMultiDrift, multiLayerRoot_spec hL hd lam, sub_self, mul_zero]

private lemma reducedMultiDrift_eq_factor {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (lam x : ℝ) :
    reducedMultiDrift hL d lam x =
      (faLayerConst d ⟨0, hL⟩ * layerProdConst d) *
        ((multiLayerRoot d lam) ^ (2 ^ L - 1) - x ^ (2 ^ L - 1)) := by
  symm
  calc (faLayerConst d ⟨0, hL⟩ * layerProdConst d) *
        ((multiLayerRoot d lam) ^ (2 ^ L - 1) - x ^ (2 ^ L - 1))
      = faLayerConst d ⟨0, hL⟩ *
          (layerProdConst d * (multiLayerRoot d lam) ^ (2 ^ L - 1) -
            layerProdConst d * x ^ (2 ^ L - 1)) := by ring
    _ = reducedMultiDrift hL d lam x := by rw [multiLayerRoot_spec hL hd lam, reducedMultiDrift]

private lemma reducedMultiDrift_pos_iff {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam x : ℝ} :
    0 < reducedMultiDrift hL d lam x ↔ x < multiLayerRoot d lam := by
  have hc : 0 < faLayerConst d ⟨0, hL⟩ * layerProdConst d :=
    mul_pos (faLayerConst_pos hd ⟨0, hL⟩) (layerProdConst_pos hd)
  rw [reducedMultiDrift_eq_factor hL hd lam x, mul_pos_iff_of_pos_left hc, sub_pos]
  exact ((odd_two_pow_sub_one hL).strictMono_pow (R := ℝ)).lt_iff_lt

private lemma reducedMultiDrift_neg_iff {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam x : ℝ} :
    reducedMultiDrift hL d lam x < 0 ↔ multiLayerRoot d lam < x := by
  have hc : 0 < faLayerConst d ⟨0, hL⟩ * layerProdConst d :=
    mul_pos (faLayerConst_pos hd ⟨0, hL⟩) (layerProdConst_pos hd)
  have hneg : reducedMultiDrift hL d lam x < 0 ↔
      0 < (faLayerConst d ⟨0, hL⟩ * layerProdConst d) *
        (x ^ (2 ^ L - 1) - (multiLayerRoot d lam) ^ (2 ^ L - 1)) := by
    rw [reducedMultiDrift_eq_factor hL hd lam x]
    constructor <;> intro h <;> linarith
  rw [hneg, mul_pos_iff_of_pos_left hc, sub_pos]
  exact ((odd_two_pow_sub_one hL).strictMono_pow (R := ℝ)).lt_iff_lt

private lemma reduced_unique_Icc {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ} {lam a b : ℝ}
    {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (reducedMultiDrift hL d lam (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (reducedMultiDrift hL d lam (g t)) (Icc a b) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  by_cases hab : a ≤ b
  · have hfc : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousWithinAt
    have hgc : ContinuousOn g (Icc a b) := fun t ht ↦ (hg t ht).continuousWithinAt
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
    set R := max (max M₁ M₂) 0
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ reducedMultiDrift hL d lam)
      (s := fun _ ↦ Icc (-R) R) (fun _ _ ↦ reducedMultiDrift_lip hL d lam R)
      hfc (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun t ht ↦ abs_le.mp ((by simpa [Real.norm_eq_abs] using hM₁ t (Ico_subset_Icc_self ht) :
        |f t| ≤ M₁).trans ((le_max_left _ _).trans (le_max_left _ _))))
      hgc (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (fun t ht ↦ abs_le.mp ((by simpa [Real.norm_eq_abs] using hM₂ t (Ico_subset_Icc_self ht) :
        |g t| ≤ M₂).trans ((le_max_right _ _).trans (le_max_left _ _)))) ha
  · exact fun t ht ↦ absurd (ht.1.trans ht.2) hab

private lemma reduced_no_crossing {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ} {lam r : ℝ}
    (hr : reducedMultiDrift hL d lam r = 0) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (reducedMultiDrift hL d lam (f t)) (Ici 0) t) :
    (f 0 = r → ∀ t ∈ Ici (0 : ℝ), f t = r) ∧
    (r < f 0 → ∀ t ∈ Ici (0 : ℝ), r < f t) ∧
    (f 0 < r → ∀ t ∈ Ici (0 : ℝ), f t < r) := by
  have hc_sol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ r) (reducedMultiDrift hL d lam r) (Ici 0) t :=
    fun t _ ↦ hr.symm ▸ hasDerivWithinAt_const t (Ici 0) r
  have heq : f 0 = r → ∀ t ∈ Ici (0 : ℝ), f t = r := fun h0 t ht ↦
    reduced_unique_Icc hL (a := 0) (b := t) (fun τ hτ ↦ (hf τ hτ.1).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hc_sol τ hτ.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩
  have hne : f 0 ≠ r → ∀ t ∈ Ici (0 : ℝ), f t ≠ r := fun h0 t ht hft ↦ by
    have h1 : ∀ τ ∈ Icc 0 t, HasDerivWithinAt (fun s ↦ f (t - s))
        (-reducedMultiDrift hL d lam (f (t - τ))) (Icc 0 t) τ := fun τ hτ ↦ by
      have hc := (hf (t - τ) (sub_nonneg.mpr hτ.2)).comp τ
        ((hasDerivWithinAt_id τ (Icc 0 t)).const_sub t)
        (fun s (hs : s ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2)
      exact hc.congr_deriv (by ring)
    have hfc : ContinuousOn (fun s ↦ f (t - s)) (Icc 0 t) :=
      fun τ hτ ↦ (h1 τ hτ).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    set R := max (max M |r|) 0
    have hlip : LipschitzOnWith
        (Real.toNNReal (|faLayerConst d ⟨0, hL⟩ * layerProdConst d| *
          ((2 ^ L - 1 : ℕ) : ℝ) * (max R 1) ^ (2 ^ L - 1)))
        (fun x ↦ -reducedMultiDrift hL d lam x) (Icc (-R) R) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, show -reducedMultiDrift hL d lam x - -reducedMultiDrift hL d lam y =
        -(reducedMultiDrift hL d lam x - reducedMultiDrift hL d lam y) by ring,
        abs_neg, ← Real.dist_eq]
      exact (reducedMultiDrift_lip hL d lam R).dist_le_mul x hx y hy
    have hrev := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ x ↦ -reducedMultiDrift hL d lam x)
      (s := fun _ ↦ Icc (-R) R) (fun _ _ ↦ hlip) hfc
      (fun τ hτ ↦ (h1 τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)))
      (fun τ hτ ↦ abs_le.mp ((by simpa [Real.norm_eq_abs] using hM τ (Ico_subset_Icc_self hτ) :
        |f (t - τ)| ≤ M).trans ((le_max_left _ _).trans (le_max_left _ _))))
      continuousOn_const
      (fun τ _ ↦ by rw [hr, neg_zero]; exact hasDerivWithinAt_const τ (Ici τ) r)
      (fun _ _ ↦ abs_le.mp ((le_max_right M |r|).trans (le_max_left _ _)))
      (by simpa using hft) ⟨ht, le_rfl⟩
    simp only [sub_self] at hrev
    exact h0 hrev
  have hfc : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  refine ⟨heq, fun hgt t ht ↦ ?_, fun hlt t ht ↦ ?_⟩
  · by_contra hle
    push Not at hle
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht (hfc.mono Icc_subset_Ici_self) ⟨hle, hgt.le⟩
    exact hne hgt.ne' c hc.1 hce
  · by_contra hge
    push Not at hge
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht (hfc.mono Icc_subset_Ici_self) ⟨hlt.le, hge⟩
    exact hne hlt.ne c hc.1 hce

private lemma exists_reduced_sol_Icc {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (lam θ₀ : ℝ) {B : ℝ} (hB : 0 < B) (hθB : |θ₀| < B)
    (hpos : reducedMultiDrift hL d lam B < 0) (hneg : 0 < reducedMultiDrift hL d lam (-B))
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ f : ℝ → ℝ, f 0 = θ₀ ∧ (∀ t ∈ Icc 0 T, |f t| < B) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt f (reducedMultiDrift hL d lam (f t)) (Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun x ↦ max (-B) (min B x)
  let g : ℝ → ℝ := fun x ↦ reducedMultiDrift hL d lam (clamp x)
  have hcm : ∀ x, clamp x ∈ Icc (-B) B := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hceq : ∀ {x}, |x| ≤ B → clamp x = x := fun hx ↦ by
    have h := abs_le.mp hx
    simp only [clamp, min_eq_right h.2, max_eq_right h.1]
  have hclip : LipschitzWith 1 clamp :=
    ((LipschitzWith.const (-B)).max ((LipschitzWith.const B).min LipschitzWith.id)).weaken
      (by norm_num)
  set K₀ : NNReal := Real.toNNReal (|faLayerConst d ⟨0, hL⟩ * layerProdConst d| *
    ((2 ^ L - 1 : ℕ) : ℝ) * (max B 1) ^ (2 ^ L - 1))
  have hglip : LipschitzWith K₀ g := LipschitzWith.of_dist_le_mul fun x y ↦
    ((reducedMultiDrift_lip hL d lam B).dist_le_mul _ (hcm x) _ (hcm y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclip.dist_le_mul x y) K₀.coe_nonneg)
  set M_bd : ℝ := |faLayerConst d ⟨0, hL⟩| * (|lam| + |layerProdConst d| * B ^ (2 ^ L - 1)) + 1
  have hM_bd_pos : 0 ≤ M_bd := by dsimp only [M_bd]; positivity
  set L₀ : NNReal := Real.toNNReal M_bd
  have hgbd : ∀ x, ‖g x‖ ≤ (L₀ : ℝ) := fun x ↦ by
    rw [Real.coe_toNNReal M_bd hM_bd_pos, Real.norm_eq_abs]
    set y := clamp x
    have hy : |y| ≤ B := abs_le.mpr (hcm x)
    dsimp only [g, reducedMultiDrift, M_bd]
    rw [abs_mul]
    have hinner : |lam - layerProdConst d * y ^ (2 ^ L - 1)| ≤
        |lam| + |layerProdConst d| * B ^ (2 ^ L - 1) :=
      calc |lam - layerProdConst d * y ^ (2 ^ L - 1)|
          ≤ |lam| + |layerProdConst d * y ^ (2 ^ L - 1)| := abs_sub _ _
        _ = |lam| + |layerProdConst d| * |y| ^ (2 ^ L - 1) := by rw [abs_mul, abs_pow]
        _ ≤ |lam| + |layerProdConst d| * B ^ (2 ^ L - 1) := by gcongr
    have hmul : |faLayerConst d ⟨0, hL⟩| * |lam - layerProdConst d * y ^ (2 ^ L - 1)| ≤
        |faLayerConst d ⟨0, hL⟩| * (|lam| + |layerProdConst d| * B ^ (2 ^ L - 1)) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    linarith
  have hpl : IsPicardLindelof (fun _ ↦ g) (tmin := 0) (tmax := T) ⟨0, ⟨le_rfl, hT⟩⟩
      θ₀ (L₀ * Real.toNNReal (T + 1)) 0 L₀ K₀ :=
    IsPicardLindelof.of_time_independent (fun x _ ↦ hgbd x) hglip.lipschitzOnWith (by
      simp only [sub_zero, max_eq_left hT, NNReal.coe_zero, NNReal.coe_mul,
        Real.coe_toNNReal (T + 1) (by linarith)]
      nlinarith [L₀.coe_nonneg])
  obtain ⟨f, hf0, hfd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hstay : ∀ t ∈ Icc 0 T, |f t| < B := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hge⟩ := hnot
    have hfc : ContinuousOn f (Icc 0 T) := fun t ht ↦ (hfd t ht).continuousWithinAt
    set S := Icc 0 T ∩ (fun t ↦ |f t|) ⁻¹' Ici B
    have hSc : IsClosed S :=
      (continuous_abs.comp_continuousOn hfc).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hSb : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₀ := sInf S
    have ht₀ : t₀ ∈ S := hSc.csInf_mem ⟨t₁, ht₁, hge⟩ hSb
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 fun h ↦ by
      have hB0 : B ≤ |f 0| := h ▸ ht₀.2
      rw [hf0] at hB0
      linarith
    have hbef : ∀ τ ∈ Ico 0 t₀, |f τ| < B := fun τ hτ ↦ by
      by_contra h
      push Not at h
      exact absurd (csInf_le hSb ⟨⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩, h⟩) (not_le_of_gt hτ.2)
    have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht₀_pos]
      infer_instance
    have hft₀ : |f t₀| = B := le_antisymm
      (le_of_tendsto ((continuous_abs.comp_continuousOn hfc t₀ ht₀.1).mono_left
        (nhdsWithin_mono t₀ fun τ (hτ : τ ∈ Ico 0 t₀) ↦ ⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩))
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hbef τ hτ).le)) ht₀.2
    have hsub : Ico 0 t₀ ⊆ Icc 0 T \ {t₀} := fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩, hτ.2.ne⟩
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hfd t₀ ht₀.1)).mono_left
      (nhdsWithin_mono t₀ hsub)
    rw [show g (f t₀) = reducedMultiDrift hL d lam (f t₀) from by
      simp only [g, hceq hft₀.le]] at hslope
    rcases eq_or_eq_neg_of_abs_eq hft₀ with hEq | hEq
    · rw [hEq] at hslope
      have hge0 : 0 ≤ reducedMultiDrift hL d lam B := ge_of_tendsto hslope
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
          rw [slope_def_field]
          exact (div_pos_of_neg_of_neg (by linarith [(abs_lt.mp (hbef τ hτ)).2, hEq])
            (sub_neg.mpr hτ.2)).le)
      linarith
    · rw [hEq] at hslope
      have hle0 : reducedMultiDrift hL d lam (-B) ≤ 0 := le_of_tendsto hslope
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
          rw [slope_def_field]
          exact (div_neg_of_pos_of_neg (by linarith [(abs_lt.mp (hbef τ hτ)).1, hEq])
            (sub_neg.mpr hτ.2)).le)
      linarith
  exact ⟨f, hf0, hstay, fun t ht ↦
    (hfd t ht).congr_deriv (by simp only [g, hceq (hstay t ht).le])⟩

private lemma exists_reduced_sol_Ici {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (lam θ₀ : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = θ₀ ∧ (∃ B > 0, ∀ t ∈ Ici (0 : ℝ), |f t| < B) ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (reducedMultiDrift hL d lam (f t)) (Ici 0) t := by
  set r := multiLayerRoot d lam
  set B := max (|θ₀| + 1) (|r| + 1)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < |θ₀| + 1) (le_max_left _ _)
  have hθB : |θ₀| < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrB : r < B :=
    lt_of_le_of_lt (le_abs_self r) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hnegB : -B < r := by
    have h1 : |r| + 1 ≤ B := le_max_right _ _
    linarith [neg_abs_le r]
  have hpos : reducedMultiDrift hL d lam B < 0 := (reducedMultiDrift_neg_iff hL hd).mpr hrB
  have hneg : 0 < reducedMultiDrift hL d lam (-B) := (reducedMultiDrift_pos_iff hL hd).mpr hnegB
  choose F hF0 hFbd hFd using fun n : ℕ ↦
    exists_reduced_sol_Icc hL lam θ₀ hB hθB hpos hneg (n + 1 : ℕ) (Nat.cast_nonneg _)
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (F m) (F n) (Icc (0 : ℝ) (m + 1 : ℕ)) := fun m n hmn ↦
    reduced_unique_Icc hL (hFd m)
      (fun t ht ↦ (hFd n t ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩).mono
        (Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)))
      (by rw [hF0 m, hF0 n])
  let f : ℝ → ℝ := fun t ↦ F (Nat.floor (max t 0)) t
  have hfeq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), f t = F n t := fun n t ht ↦ by
    set m := Nat.floor (max t 0)
    have htm : t ≤ (m + 1 : ℕ) := by
      have h1 : max t 0 < (m : ℝ) + 1 := Nat.lt_floor_add_one (max t 0)
      rw [max_eq_left ht.1] at h1
      push_cast
      linarith
    rcases le_total m n with hmn | hnm
    · exact hagree m n hmn ⟨ht.1, htm⟩
    · exact (hagree n m hnm ht).symm
  refine ⟨f, by rw [hfeq 0 0 ⟨le_rfl, by norm_num⟩, hF0 0],
    ⟨B, hB, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have htn : t ∈ Icc (0 : ℝ) (Nat.floor t + 1 : ℕ) :=
      ⟨ht, by have := Nat.lt_floor_add_one t; push_cast; linarith⟩
    rw [hfeq (Nat.floor t) t htn]
    exact hFbd _ t htn
  · set n := Nat.floor t + 1
    have hlt : t < (n + 1 : ℕ) := by
      have := Nat.lt_floor_add_one t
      push_cast [n]
      linarith
    have hnhds : Icc (0 : ℝ) (n + 1 : ℕ) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (n + 1 : ℕ), isOpen_Iio, hlt, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
    have hd_fn : HasDerivWithinAt (F n) (reducedMultiDrift hL d lam (f t)) (Ici 0) t := by
      rw [hfeq n t ⟨ht, hlt.le⟩]
      exact (hFd n t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    exact hd_fn.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun τ hτ ↦ hfeq n τ hτ)
      (hfeq n t ⟨ht, hlt.le⟩)

private lemma reduced_tendsto_root {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (reducedMultiDrift hL d lam (f t)) (Ici 0) t) :
    Tendsto f atTop (𝓝 (multiLayerRoot d lam)) := by
  set r := multiLayerRoot d lam
  have hr0 : reducedMultiDrift hL d lam r = 0 := reducedMultiDrift_root hL hd lam
  have hnc := reduced_no_crossing hL hr0 hf
  have hfc : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hlim_ex : ∃ q : ℝ, Tendsto f atTop (𝓝 q) := by
    rcases lt_trichotomy (f 0) r with hlt | heq | hgt
    · have hsm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hfc
        (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ (reducedMultiDrift_pos_iff hL hd).mpr (hnc.2.2 hlt t (interior_subset ht)))
      let g : ℝ → ℝ := fun t ↦ f (max t 0)
      have hgm : Monotone g := fun a b hab ↦ by
        by_cases h : max a 0 = max b 0
        · simp [g, h]
        · exact (hsm (le_max_right a 0) (le_max_right b 0)
            (lt_of_le_of_ne (max_le_max_right 0 hab) h)).le
      refine ⟨⨆ t, g t, (tendsto_atTop_ciSup hgm ⟨r, ?_⟩).congr'
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [g, max_eq_left ht]⟩)⟩
      rintro _ ⟨t, rfl⟩
      exact (hnc.2.2 hlt (max t 0) (le_max_right t 0)).le
    · exact ⟨r, tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hnc.1 heq t ht).symm⟩)⟩
    · have hsa := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hfc
        (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ (reducedMultiDrift_neg_iff hL hd).mpr (hnc.2.1 hgt t (interior_subset ht)))
      let g : ℝ → ℝ := fun t ↦ f (max t 0)
      have hga : Antitone g := fun a b hab ↦ by
        by_cases h : max a 0 = max b 0
        · simp [g, h]
        · exact (hsa (le_max_right a 0) (le_max_right b 0)
            (lt_of_le_of_ne (max_le_max_right 0 hab) h)).le
      refine ⟨⨅ t, g t, (tendsto_atTop_ciInf hga ⟨r, ?_⟩).congr'
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [g, max_eq_left ht]⟩)⟩
      rintro _ ⟨t, rfl⟩
      exact (hnc.2.1 hgt (max t 0) (le_max_right t 0)).le
  obtain ⟨q, hq⟩ := hlim_ex
  have hq_drift : reducedMultiDrift hL d lam q = 0 := by
    by_contra hdr
    have hdiff0 : Tendsto (fun n : ℕ ↦ f ((n : ℝ) + 1) - f (n : ℝ)) atTop (𝓝 0) := by
      have h1 := (hq.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).sub (hq.comp tendsto_natCast_atTop_atTop)
      rw [sub_self] at h1
      exact h1
    have hdrift_lim := ((continuous_reducedMultiDrift hL d lam).tendsto q).comp hq
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hdrift_lim.eventually (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hdr))))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hdiff0.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos (abs_pos.mpr hdr))))
    set n := max M (Nat.ceil (max N 0))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f (fun τ ↦ reducedMultiDrift hL d lam (f τ))
      (by linarith : (n : ℝ) < (n : ℝ) + 1) (hfc.mono fun τ hτ ↦ hn0.trans hτ.1)
      (fun τ hτ ↦ (hf τ (hn0.trans hτ.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hn0 hτ.1)))
    have hclose :
        |reducedMultiDrift hL d lam (f c) - reducedMultiDrift hL d lam q| <
          |reducedMultiDrift hL d lam q| / 2 :=
      hN c ((le_max_left N 0).trans (((Nat.le_ceil _).trans
        (by exact_mod_cast le_max_right M _)).trans hc.1.le))
    have hsmall : |f ((n : ℝ) + 1) - f (n : ℝ)| < |reducedMultiDrift hL d lam q| / 2 := by
      have hm := hM n (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hm
      exact hm
    rw [add_sub_cancel_left, div_one] at hce
    rw [← hce] at hsmall
    have htri := abs_sub_abs_le_abs_sub (reducedMultiDrift hL d lam q)
      (reducedMultiDrift hL d lam (f c))
    rw [abs_sub_comm] at hclose
    linarith
  have hqr : q = r := by
    have hd0 : faLayerConst d ⟨0, hL⟩ ≠ 0 := (faLayerConst_pos hd ⟨0, hL⟩).ne'
    rw [reducedMultiDrift, mul_eq_zero, or_iff_right hd0, sub_eq_zero] at hq_drift
    exact (multiLayerRoot_unique hL hd).mp hq_drift.symm
  exact hqr ▸ hq

/-- Monotonicity dichotomy for the first-layer trajectory `θ₁(t) = θ ⟨0, hL⟩ t` along any
power-law initialized solution of `isMultiLayerFASol d lam θ` relative to the unique equilibrium
root `r = multiLayerRoot d lam`. -/
theorem multiLayer_theta1_monotone {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) {lam θ₀ : ℝ} {θ : Fin L → ℝ → ℝ}
    (hsol : isMultiLayerFASol d lam θ)
    (hinit : ∀ ℓ : Fin L, θ ℓ 0 = layerInitCoeff d ℓ * θ₀ ^ (2 ^ ℓ.val)) :
    let r := multiLayerRoot d lam
    (θ₀ < r →
      (∀ t ∈ Ici (0 : ℝ), θ ⟨0, hL⟩ t < r) ∧
      (∀ t > (0 : ℝ), 0 < deriv (θ ⟨0, hL⟩) t) ∧
      StrictMonoOn (θ ⟨0, hL⟩) (Ici 0)) ∧
    (r < θ₀ →
      (∀ t ∈ Ici (0 : ℝ), r < θ ⟨0, hL⟩ t) ∧
      (∀ t > (0 : ℝ), deriv (θ ⟨0, hL⟩) t < 0) ∧
      StrictAntiOn (θ ⟨0, hL⟩) (Ici 0)) ∧
    (θ₀ = r →
      (∀ t ∈ Ici (0 : ℝ), θ ⟨0, hL⟩ t = r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∏ ℓ : Fin L, θ ℓ t = lam)) := by
  intro r
  have hθ0 : θ ⟨0, hL⟩ 0 = θ₀ := by
    rw [hinit ⟨0, hL⟩, layerInitCoeff_zero]
    ring
  have hinit' : ∀ ℓ : Fin L, θ ℓ 0 = layerInitCoeff d ℓ * (θ ⟨0, hL⟩ 0) ^ (2 ^ ℓ.val) := by
    rw [hθ0]
    exact hinit
  obtain ⟨_, hprod, hred⟩ := multiLayerFA_power_law_reduction hL hd hsol hinit'
  have hf : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (θ ⟨0, hL⟩) (reducedMultiDrift hL d lam (θ ⟨0, hL⟩ t)) (Ici 0) t := hred
  have hfc : ContinuousOn (θ ⟨0, hL⟩) (Ici 0) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hnc := reduced_no_crossing hL (reducedMultiDrift_root hL hd lam) hf
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · have hlt' : ∀ t ∈ Ici (0 : ℝ), θ ⟨0, hL⟩ t < r := hnc.2.2 (hθ0.trans_lt hlt)
    refine ⟨hlt', fun t ht ↦ ?_, ?_⟩
    · rw [((hf t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact (reducedMultiDrift_pos_iff hL hd).mpr (hlt' t ht.le)
    · exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hfc
        (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ (reducedMultiDrift_pos_iff hL hd).mpr (hlt' t (interior_subset ht)))
  · have hgt' : ∀ t ∈ Ici (0 : ℝ), r < θ ⟨0, hL⟩ t := hnc.2.1 (hgt.trans_eq hθ0.symm)
    refine ⟨hgt', fun t ht ↦ ?_, ?_⟩
    · rw [((hf t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact (reducedMultiDrift_neg_iff hL hd).mpr (hgt' t ht.le)
    · exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hfc
        (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ (reducedMultiDrift_neg_iff hL hd).mpr (hgt' t (interior_subset ht)))
  · have heq' : ∀ t ∈ Ici (0 : ℝ), θ ⟨0, hL⟩ t = r := hnc.1 (hθ0.trans heq)
    refine ⟨heq', fun t ht ↦ ?_⟩
    rw [hprod t ht, heq' t ht]
    exact multiLayerRoot_spec hL hd lam

/-- Extended `L`-layer Feedback Alignment convergence and reduction theorem: for any `L > 0`,
positive hidden-layer constants `d`, target signal `λ ∈ ℝ`, and first-layer initial weight
`θ₀ ∈ ℝ`, the power-law initialization scheme with `C ℓ = 2^ℓ * layerInitCoeff d ℓ > 0` and
`𝔎 = layerProdConst d > 0` yields a unique global solution `θ` on `[0, ∞)` satisfying
`θ_ℓ(t) = (C_ℓ / 2^ℓ) θ₁(t)^{2^ℓ}`, `θ₁' = d₁ (λ - 𝔎 θ₁^{2^L - 1})`, uniform boundedness,
`θ₁(t) → multiLayerRoot d lam`, and `∏_ℓ θ_ℓ(t) → λ` as `t → ∞`. -/
theorem fa_conv_multiLayer_detailed {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (lam θ₀ : ℝ) :
    let C : Fin L → ℝ := fun ℓ ↦ (2 : ℝ) ^ ℓ.val * layerInitCoeff d ℓ
    0 < layerProdConst d ∧
    (∀ ℓ : Fin L, 0 < C ℓ ∧ C ℓ / (2 : ℝ) ^ ℓ.val = layerInitCoeff d ℓ) ∧
    ∃ θ : Fin L → ℝ → ℝ,
      isMultiLayerFASol d lam θ ∧
      θ ⟨0, hL⟩ 0 = θ₀ ∧
      (∀ ℓ : Fin L, θ ℓ 0 = (C ℓ / (2 : ℝ) ^ ℓ.val) * θ₀ ^ (2 ^ ℓ.val)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
        θ ℓ t = (C ℓ / (2 : ℝ) ^ ℓ.val) * (θ ⟨0, hL⟩ t) ^ (2 ^ ℓ.val)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θ ⟨0, hL⟩)
          (faLayerConst d ⟨0, hL⟩ * (lam - layerProdConst d * (θ ⟨0, hL⟩ t) ^ (2 ^ L - 1)))
          (Ici 0) t) ∧
      (∀ φ : Fin L → ℝ → ℝ, isMultiLayerFASol d lam φ →
        (∀ ℓ : Fin L, φ ℓ 0 = θ ℓ 0) → ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L, φ ℓ t = θ ℓ t) ∧
      (∃ B > 0, ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L, |θ ℓ t| ≤ B) ∧
      Tendsto (θ ⟨0, hL⟩) atTop (𝓝 (multiLayerRoot d lam)) ∧
      Tendsto (fun t ↦ ∏ ℓ : Fin L, θ ℓ t) atTop (𝓝 lam) := by
  intro C
  have hC : ∀ ℓ : Fin L, 0 < C ℓ ∧ C ℓ / (2 : ℝ) ^ ℓ.val = layerInitCoeff d ℓ := fun ℓ ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ.val := by positivity
    exact ⟨mul_pos h2 (layerInitCoeff_pos hd ℓ), mul_div_cancel_left₀ _ h2.ne'⟩
  obtain ⟨f, hf0, ⟨B₀, hB₀, hfbd⟩, hfd⟩ := exists_reduced_sol_Ici hL hd lam θ₀
  let θ : Fin L → ℝ → ℝ := fun ℓ t ↦ layerInitCoeff d ℓ * (f t) ^ (2 ^ ℓ.val)
  have hθ0_fun : θ ⟨0, hL⟩ = f := by
    ext t
    dsimp only [θ]
    rw [layerInitCoeff_zero]
    ring
  have hsol : isMultiLayerFASol d lam θ := multiLayerFA_of_reduced_sol hL hd hfd
  have hflim : Tendsto f atTop (𝓝 (multiLayerRoot d lam)) := reduced_tendsto_root hL hd hfd
  have hprod_lim : Tendsto (fun t ↦ ∏ ℓ : Fin L, θ ℓ t) atTop (𝓝 lam) := by
    have hcont : Continuous (fun x : ℝ ↦ layerProdConst d * x ^ (2 ^ L - 1)) := by fun_prop
    have hlim1 := (hcont.tendsto (multiLayerRoot d lam)).comp hflim
    rw [multiLayerRoot_spec hL hd lam] at hlim1
    exact hlim1.congr' (Filter.eventually_atTop.mpr ⟨0, fun t _ ↦
      (power_law_full_prod d (f t)).symm⟩)
  set M₀ := max B₀ 1
  have hM₀ : 1 ≤ M₀ := le_max_right _ _
  set B_all := (1 + ∑ ℓ : Fin L, layerInitCoeff d ℓ) * M₀ ^ (2 ^ L)
  have hB_all_pos : 0 < B_all := by
    have hsum_nn : 0 ≤ ∑ ℓ : Fin L, layerInitCoeff d ℓ :=
      Finset.sum_nonneg fun ℓ _ ↦ (layerInitCoeff_pos hd ℓ).le
    dsimp only [B_all]
    positivity
  have hθ_bdd : ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L, |θ ℓ t| ≤ B_all := fun t ht ℓ ↦ by
    dsimp only [θ, B_all]
    rw [abs_mul, abs_of_pos (layerInitCoeff_pos hd ℓ), abs_pow]
    have hc_le : layerInitCoeff d ℓ ≤ 1 + ∑ j : Fin L, layerInitCoeff d j := by
      have hmem : layerInitCoeff d ℓ ≤ ∑ j : Fin L, layerInitCoeff d j :=
        Finset.single_le_sum (fun j _ ↦ (layerInitCoeff_pos hd j).le) (Finset.mem_univ ℓ)
      linarith
    have hfM : |f t| ≤ M₀ := (hfbd t ht).le.trans (le_max_left _ _)
    have hpow_le : |f t| ^ (2 ^ ℓ.val) ≤ M₀ ^ (2 ^ L) :=
      (pow_le_pow_left₀ (abs_nonneg _) hfM _).trans
        (pow_le_pow_right₀ hM₀ (Nat.pow_le_pow_right (by decide) ℓ.isLt.le))
    exact mul_le_mul hc_le hpow_le (by positivity) (by linarith [layerInitCoeff_pos hd ℓ])
  refine ⟨layerProdConst_pos hd, hC, θ, hsol, ?_, ?_, ?_, ?_, ?_, ⟨B_all, hB_all_pos, hθ_bdd⟩,
    hθ0_fun ▸ hflim, hprod_lim⟩
  · rw [hθ0_fun, hf0]
  · intro ℓ
    rw [(hC ℓ).2]
    dsimp only [θ]
    rw [hf0]
  · intro t _ ℓ
    rw [(hC ℓ).2, hθ0_fun]
  · intro t ht
    rw [hθ0_fun]
    exact hfd t ht
  · intro φ hφ hφ0 t ht ℓ
    exact multiLayerFA_unique_on_Ici hφ hsol hφ0 t ht ℓ

/-- Global convergence of continuous `L`-layer scalar Feedback Alignment: for any `L > 0`,
positive hidden-layer Feedback Alignment constants `d`, target signal `λ ∈ ℝ`, and initial first
layer weight `θ₀ ∈ ℝ`, the deterministic power-law initialization `θ ℓ 0 = layerInitCoeff d ℓ *
θ₀^{2^ℓ}` with positive prefix-dependent constants `layerInitCoeff d ℓ > 0` admits a unique global
solution `θ` of `isMultiLayerFASol d lam` on `[0, ∞)`, which stays uniformly bounded and satisfies
`θ₁(t) → multiLayerRoot d lam` and `∏_ℓ θ_ℓ(t) → λ` as `t → ∞`. -/
theorem fa_conv_Llayers {L : ℕ} (hL : 0 < L) {d : Fin (L - 1) → ℝ}
    (hd : ∀ i : Fin (L - 1), 0 < d i) (lam θ₀ : ℝ) :
    (∀ ℓ : Fin L, 0 < layerInitCoeff d ℓ) ∧
    ∃ θ : Fin L → ℝ → ℝ,
      isMultiLayerFASol d lam θ ∧
      θ ⟨0, hL⟩ 0 = θ₀ ∧
      (∀ ℓ : Fin L, θ ℓ 0 = layerInitCoeff d ℓ * θ₀ ^ (2 ^ ℓ.val)) ∧
      (∀ φ : Fin L → ℝ → ℝ, isMultiLayerFASol d lam φ →
        (∀ ℓ : Fin L, φ ℓ 0 = θ ℓ 0) → ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L, φ ℓ t = θ ℓ t) ∧
      (∃ B > 0, ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L, |θ ℓ t| ≤ B) ∧
      Tendsto (θ ⟨0, hL⟩) atTop (𝓝 (multiLayerRoot d lam)) ∧
      Tendsto (fun t ↦ ∏ ℓ : Fin L, θ ℓ t) atTop (𝓝 lam) := by
  obtain ⟨_, hC, θ, hsol, hθ0, hinit, _, _, huniq, hbdd, hlim1, hlimP⟩ :=
    fa_conv_multiLayer_detailed hL hd lam θ₀
  refine ⟨layerInitCoeff_pos hd, θ, hsol, hθ0, ?_, huniq, hbdd, hlim1, hlimP⟩
  intro ℓ
  rw [← (hC ℓ).2]
  exact hinit ℓ

/-- Concrete non-vacuity witness for 3-layer Feedback Alignment with `d = ![2, 5 / 2]`, `λ = 1`,
and negative initial weight `θ₀ = -1`: explicitly evaluates the power-law coefficients
`layerInitCoeff (![2, 5 / 2]) = ![1, 5 / 8, 5 / 64]` and product constant
`layerProdConst (L := 3) (![2, 5 / 2]) = 25 / 512`, and establishes strict monotonicity of
`θ₁(t)` together with global convergence `θ₃(t) θ₂(t) θ₁(t) → 1`. -/
theorem fa_conv_Llayers_fig4_witness :
    let d : Fin 2 → ℝ := ![2, 5 / 2]
    layerInitCoeff d = ![1, 5 / 8, 5 / 64] ∧
    layerProdConst (L := 3) d = 25 / 512 ∧
    ∃ θ : Fin 3 → ℝ → ℝ,
      isMultiLayerFASol d 1 θ ∧
      θ 0 0 = -1 ∧
      θ 1 0 = 5 / 8 ∧
      θ 2 0 = 5 / 64 ∧
      StrictMonoOn (θ 0) (Ici 0) ∧
      Tendsto (θ 0) atTop (𝓝 ((512 / 25 : ℝ) ^ ((1 : ℝ) / 7))) ∧
      Tendsto (fun t ↦ ∏ ℓ : Fin 3, θ ℓ t) atTop (𝓝 1) := by
  intro d
  have hd : ∀ i : Fin 2, 0 < d i := by
    intro i
    fin_cases i <;> simp [d]
  have hc0 : layerInitCoeff d (0 : Fin 3) = 1 := layerInitCoeff_zero d (by decide : 0 < 3)
  have hc1 : layerInitCoeff d (1 : Fin 3) = 5 / 8 := by
    have hS1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl,
      layerInitCoeff_succ (L := 3) d 0 (by decide)]
    change (faLayerConst d (1 : Fin 3) / ((2 : ℝ) ^ 1 * faLayerConst d (0 : Fin 3))) *
      (∏ j ∈ Finset.univ.filter (· < (1 : Fin 3)), layerInitCoeff d j) = 5 / 8
    rw [hS1, Finset.prod_singleton, hc0, faLayerConst_of_lt d (1 : Fin 3) (by decide),
      faLayerConst_of_lt d (0 : Fin 3) (by decide)]
    norm_num [d]
  have hc2 : layerInitCoeff d (2 : Fin 3) = 5 / 64 := by
    have hS2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    rw [show (2 : Fin 3) = ⟨1 + 1, by decide⟩ from rfl,
      layerInitCoeff_succ (L := 3) d 1 (by decide)]
    change (faLayerConst d (2 : Fin 3) / ((2 : ℝ) ^ 2 * faLayerConst d (0 : Fin 3))) *
      (∏ j ∈ Finset.univ.filter (· < (2 : Fin 3)), layerInitCoeff d j) = 5 / 64
    rw [hS2, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hc0, hc1,
      faLayerConst_last d (2 : Fin 3) (by decide), faLayerConst_of_lt d (0 : Fin 3) (by decide)]
    norm_num [d]
  have hcoeff : layerInitCoeff d = ![1, 5 / 8, 5 / 64] := by
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hprod : layerProdConst (L := 3) d = 25 / 512 := by
    rw [layerProdConst_def, Fin.prod_univ_three, hc0, hc1, hc2]
    norm_num
  have hroot : multiLayerRoot (L := 3) d 1 = (512 / 25 : ℝ) ^ ((1 : ℝ) / 7) := by
    rw [multiLayerRoot_def, hprod]
    norm_num
  obtain ⟨_, θ, hsol, hθ0, hinit, _, _, hlim1, hlimP⟩ :=
    fa_conv_Llayers (by decide : 0 < 3) hd 1 (-1)
  have hmono := (multiLayer_theta1_monotone (by decide : 0 < 3) hd hsol hinit).1 (by
    rw [hroot]
    have hpos : 0 < (512 / 25 : ℝ) ^ ((1 : ℝ) / 7) := by positivity
    linarith)
  refine ⟨hcoeff, hprod, θ, hsol, hθ0, ?_, ?_, hmono.2.2, hroot ▸ hlim1, hlimP⟩
  · rw [hinit 1, hc1]
    norm_num
  · rw [hinit 2, hc2]
    norm_num

end Papers.arxiv_2110_10815
