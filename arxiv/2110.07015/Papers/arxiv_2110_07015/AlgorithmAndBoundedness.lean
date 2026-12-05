/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Weak and Strong Convergence of
   Generalized Proximal Point Algorithms with Relaxed Parameters", arXiv:2110.07015,
   https://arxiv.org/abs/2110.07015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07015.ResolventAndCluster
public import Papers.arxiv_2110_07015.Sequences

/-!
# Generalized Proximal Point Algorithms and Boundedness Criteria

Formalization of Section 3 (*Generalized proximal point algorithms*, subsection *Boundedness*) of
Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed
Parameters* (`arXiv:2110.07015`):

- `gppaIter`: the generalized proximal point iteration
  `x_{k+1} = α_k u + β_k x_k + γ_k J_{c_k A}(x_k) + δ_k e_k` (``);
- `gppaIter_succ_reflectedResolvent` (``);
- `norm_gppaIter_succ_sub_le`, `norm_gppaIter_succ_sub_sq_le_phi`,
  `norm_gppaIter_succ_sub_sq_le_sub_resolvent`, and `norm_gppaIter_succ_sub_sq_le_inner`
  (``(i)–(iv));
- `isBounded_range_gppaIter` (``(i)–(iv)) and
  `isBounded_range_gppaIter_of_pos` (``).

Note: the condition `∀ k, 0 ≤ γ k * (β k + γ k)` in `norm_gppaIter_succ_sub_sq_le_sub_resolvent`
expresses `inf_{k ∈ ℕ} γ_k (β_k + γ_k) ≥ 0` without relying on Lean's `⨅` default value `0`
on sets not bounded below, and `isBounded_range_gppaIter` guards `limsup` with explicit
`IsBoundedUnder (· ≤ ·) atTop`.
-/

@[expose] public section

open Bornology Filter Metric MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

/-! ### Iteration Definition and Reflected-Operator Representation -/

section Definition

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Generalized proximal point algorithm iteration (``):
`x_{k+1} = α_k • u + β_k • x_k + γ_k • J_{c_k A}(x_k) + δ_k • e_k`. -/
noncomputable def gppaIter (u : H) (A : H → Set H) (c α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    ℕ → H
  | 0 => x₀
  | k + 1 =>
      α k • u + β k • gppaIter u A c α β γ δ e x₀ k +
        γ k • resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k) + δ k • e k

/-- Definitional unfolding of `gppaIter`. -/
theorem gppaIter_def (u : H) (A : H → Set H) (c α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    ∀ k : ℕ, gppaIter u A c α β γ δ e x₀ k =
      match k with
      | 0 => x₀
      | m + 1 =>
          α m • u + β m • gppaIter u A c α β γ δ e x₀ m +
            γ m • resolvent A (c m) (gppaIter u A c α β γ δ e x₀ m) + δ m • e m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `gppaIter`. -/
@[simp, grind =] theorem gppaIter_zero (u : H) (A : H → Set H) (c α β γ δ : ℕ → ℝ)
    (e : ℕ → H) (x₀ : H) : gppaIter u A c α β γ δ e x₀ 0 = x₀ := rfl

/-- Recursive step of `gppaIter`. -/
@[simp, grind =] theorem gppaIter_succ (u : H) (A : H → Set H) (c α β γ δ : ℕ → ℝ)
    (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaIter u A c α β γ δ e x₀ (k + 1) =
      α k • u + β k • gppaIter u A c α β γ δ e x₀ k +
        γ k • resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k) + δ k • e k := rfl

/-- Reflected-operator step identity (``):
`x_{k+1} = (β_k + γ_k / 2) • x_k + (γ_k / 2) • T_k(x_k) + α_k • u + δ_k • e_k` where
`T_k := 2 J_{c_k A} - I`. -/
theorem gppaIter_succ_reflectedResolvent (u : H) (A : H → Set H) (c α β γ δ : ℕ → ℝ)
    (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaIter u A c α β γ δ e x₀ (k + 1) =
      (β k + γ k / 2) • gppaIter u A c α β γ δ e x₀ k +
        (γ k / 2) • reflectedResolvent A (c k) (gppaIter u A c α β γ δ e x₀ k) +
        α k • u + δ k • e k := by
  rw [gppaIter_succ, reflectedResolvent_apply, add_smul, smul_sub, smul_smul,
    show γ k / 2 * 2 = γ k by ring]
  abel

/-- Congruence of `gppaIter` when two operators agree on all resolvent iterates `J_{c_k A}(x_k)`.
-/
theorem gppaIter_congr_resolvent (u : H) {A B : H → Set H} (c α β γ δ : ℕ → ℝ) (e : ℕ → H)
    (x₀ : H)
    (heq : ∀ k, resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k) =
      resolvent B (c k) (gppaIter u A c α β γ δ e x₀ k)) (k : ℕ) :
    gppaIter u A c α β γ δ e x₀ k = gppaIter u B c α β γ δ e x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gppaIter_succ, gppaIter_succ, ← ih, heq k]

end Definition

/-! ### Fundamental One-Step Estimates (`leamma:xkTk` & `lemma:xk+1-p`) -/

section OneStepEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_reflectedResolvent_sub_le_of_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℝ} (hc : 0 < c) {p : H} (hp : p ∈ zeroSet A) (y : H) :
    ‖reflectedResolvent A c y - p‖ ≤ ‖y - p‖ := by
  have hp_fix : reflectedResolvent A c p = p := (isFixedPt_reflectedResolvent_iff hA hc).mpr hp
  have h := (lipschitzWith_one_reflectedResolvent hA hc).dist_le_mul y p
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, hp_fix] using h

/-- Norm step estimate ``(i):
`‖x_{k+1} - p‖ ≤ (|β_k + γ_k / 2| + |γ_k / 2|) * ‖x_k - p‖ +`
`‖α_k u + δ_k e_k - (1 - β_k - γ_k) p‖`. -/
theorem norm_gppaIter_succ_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {p : H} (hp : p ∈ zeroSet A) (k : ℕ) :
    let x := gppaIter u A c α β γ δ e x₀
    ‖x (k + 1) - p‖ ≤ (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ +
      ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ := by
  intro x
  let T : H → H := reflectedResolvent A (c k)
  have hT_le : ‖T (x k) - p‖ ≤ ‖x k - p‖ :=
    norm_reflectedResolvent_sub_le_of_zeroSet hA (hc k) hp (x k)
  have hid : x (k + 1) - p =
      (β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p) +
        (α k • u + δ k • e k - (1 - β k - γ k) • p) := by
    dsimp only [x, T]
    rw [gppaIter_succ_reflectedResolvent]
    module
  calc ‖x (k + 1) - p‖
      ≤ ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p)‖ +
          ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ := by rw [hid]; exact norm_add_le _ _
    _ ≤ ‖(β k + γ k / 2) • (x k - p)‖ + ‖(γ k / 2) • (T (x k) - p)‖ +
          ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = |β k + γ k / 2| * ‖x k - p‖ + |γ k / 2| * ‖T (x k) - p‖ +
          ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ +
          ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ := by
        nlinarith [abs_nonneg (γ k / 2), hT_le]

/-- Squared-norm step estimate ``(ii). -/
theorem norm_gppaIter_succ_sub_sq_le_phi {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {p : H} (hp : p ∈ zeroSet A) (k : ℕ) :
    let x := gppaIter u A c α β γ δ e x₀
    let T := reflectedResolvent A (c k)
    let ξ := (|β k + γ k / 2| + |γ k / 2|) ^ 2
    let φ := 1 - β k - γ k
    let ψ := 1 - α k - β k - γ k
    let F := ‖δ k • e k - ψ • u‖
    let G := F + 2 * ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p) + φ • (u - p)‖
    ‖x (k + 1) - p‖ ^ 2 ≤ ξ * ‖x k - p‖ ^ 2 +
      2 * φ * ⟪u - p, x (k + 1) - p - δ k • e k + ψ • u⟫_ℝ + F * G := by
  intro x T ξ φ ψ F G
  have hT_le : ‖T (x k) - p‖ ≤ ‖x k - p‖ :=
    norm_reflectedResolvent_sub_le_of_zeroSet hA (hc k) hp (x k)
  let w₁ : H := (β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p)
  let w₂ : H := w₁ + φ • (u - p)
  let w₃ : H := δ k • e k - ψ • u
  have hid₁ : x (k + 1) - p = w₂ + w₃ := by
    dsimp only [x, T, w₂, w₁, w₃, φ, ψ]
    rw [gppaIter_succ_reflectedResolvent]
    module
  have hstep₁ : ‖x (k + 1) - p‖ ^ 2 ≤ ‖w₂‖ ^ 2 + F * G := by
    rw [hid₁]
    have h := norm_add_sq_le_add_mul w₂ w₃
    dsimp only [F, G, w₃, w₂, w₁] at h ⊢
    linarith
  have hstep₂ : ‖w₂‖ ^ 2 ≤ ‖w₁‖ ^ 2 + 2 * φ * ⟪u - p, x (k + 1) - p - δ k • e k + ψ • u⟫_ℝ := by
    have hadd := norm_add_sq_le_add_two_inner w₁ (φ • (u - p))
    have heq_rhs : w₁ + φ • (u - p) = x (k + 1) - p - δ k • e k + ψ • u := by
      rw [hid₁]
      dsimp only [w₂, w₃]
      abel
    rw [real_inner_smul_left, heq_rhs] at hadd
    change ‖w₁ + φ • (u - p)‖ ^ 2 ≤ _
    rw [heq_rhs]
    linarith
  have hstep₃ : ‖w₁‖ ^ 2 ≤ ξ * ‖x k - p‖ ^ 2 := by
    have htri : ‖w₁‖ ≤ (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ := by
      dsimp only [w₁]
      calc ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p)‖
          ≤ ‖(β k + γ k / 2) • (x k - p)‖ + ‖(γ k / 2) • (T (x k) - p)‖ := norm_add_le _ _
        _ = |β k + γ k / 2| * ‖x k - p‖ + |γ k / 2| * ‖T (x k) - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ := by
            nlinarith [abs_nonneg (γ k / 2), hT_le]
    dsimp only [ξ]
    calc ‖w₁‖ ^ 2 ≤ ((|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (|β k + γ k / 2| + |γ k / 2|) ^ 2 * ‖x k - p‖ ^ 2 := by ring
  linarith

/-- Squared-norm estimate with resolvent dissipation ``(iii).
The hypothesis `∀ k, 0 ≤ γ k * (β k + γ k)` expresses `inf_{k ∈ ℕ} γ_k (β_k + γ_k) ≥ 0` without
relying on Lean's `⨅` default value `0` on sets not bounded below. -/
theorem norm_gppaIter_succ_sub_sq_le_sub_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {p : H} (hp : p ∈ zeroSet A) (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k)) (k : ℕ) :
    let x := gppaIter u A c α β γ δ e x₀
    let M := ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖
    ‖x (k + 1) - p‖ ^ 2 ≤ (β k + γ k) ^ 2 * ‖x k - p‖ ^ 2 -
      γ k * (2 * β k + γ k) * ‖x k - resolvent A (c k) (x k)‖ ^ 2 +
      2 * M * ‖x (k + 1) - p‖ := by
  intro x M
  have hp_fix : resolvent A (c k) p = p := (hA.isFixedPt_resolvent_iff (hc k)).mpr hp
  have hfirm :
      ‖x k - resolvent A (c k) (x k)‖ ^ 2 ≤ ⟪x k - p, x k - resolvent A (c k) (x k)⟫_ℝ := by
    have hc_sub := (isFirmlyNonexpansive_iff_isCocoercive_one.mp
      (isFirmlyNonexpansive_sub_id_iff.mpr (hA.isFirmlyNonexpansive_resolvent (hc k)))) (x k) p
    simp only [hp_fix, sub_self, sub_zero, one_mul] at hc_sub
    rwa [real_inner_comm] at hc_sub
  have hinner : ⟪x k - p, resolvent A (c k) (x k) - x k⟫_ℝ ≤
      -‖x k - resolvent A (c k) (x k)‖ ^ 2 := by
    rw [show resolvent A (c k) (x k) - x k = -(x k - resolvent A (c k) (x k)) by abel,
      inner_neg_right]
    linarith
  let w₁ : H := (β k + γ k) • (x k - p) + γ k • (resolvent A (c k) (x k) - x k)
  let w₂ : H := α k • u + δ k • e k - (1 - β k - γ k) • p
  have hid : x (k + 1) - p = w₁ + w₂ := by
    dsimp only [x, w₁, w₂]
    rw [gppaIter_succ]
    module
  have hstep1 : ‖x (k + 1) - p‖ ^ 2 ≤ ‖w₁‖ ^ 2 + 2 * M * ‖x (k + 1) - p‖ := by
    rw [hid]
    simpa only [M, w₂] using norm_add_sq_le_add_two_norm w₁ w₂
  have hstep2 : ‖w₁‖ ^ 2 = (β k + γ k) ^ 2 * ‖x k - p‖ ^ 2 +
      γ k ^ 2 * ‖x k - resolvent A (c k) (x k)‖ ^ 2 +
      2 * (γ k * (β k + γ k)) * ⟪x k - p, resolvent A (c k) (x k) - x k⟫_ℝ := by
    dsimp only [w₁]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, norm_sub_rev (resolvent A (c k) (x k)) (x k),
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hmul : 2 * (γ k * (β k + γ k)) * ⟪x k - p, resolvent A (c k) (x k) - x k⟫_ℝ ≤
      2 * (γ k * (β k + γ k)) * (-‖x k - resolvent A (c k) (x k)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two (hγβ k))
  linarith

/-- Squared-norm inner-product step estimate ``(iv). -/
theorem norm_gppaIter_succ_sub_sq_le_inner {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {p : H} (hp : p ∈ zeroSet A) (k : ℕ) :
    let x := gppaIter u A c α β γ δ e x₀
    ‖x (k + 1) - p‖ ^ 2 ≤ (|β k + γ k / 2| + |γ k / 2|) ^ 2 * ‖x k - p‖ ^ 2 +
      2 * ⟪α k • u + δ k • e k - (1 - β k - γ k) • p, x (k + 1) - p⟫_ℝ := by
  intro x
  let T := reflectedResolvent A (c k)
  have hT_le : ‖T (x k) - p‖ ≤ ‖x k - p‖ :=
    norm_reflectedResolvent_sub_le_of_zeroSet hA (hc k) hp (x k)
  let w₁ : H := (β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p)
  let w₂ : H := α k • u + δ k • e k - (1 - β k - γ k) • p
  have hid : x (k + 1) - p = w₁ + w₂ := by
    dsimp only [x, T, w₁, w₂]
    rw [gppaIter_succ_reflectedResolvent]
    module
  have hstep1 : ‖x (k + 1) - p‖ ^ 2 ≤ ‖w₁‖ ^ 2 + 2 * ⟪w₂, x (k + 1) - p⟫_ℝ := by
    rw [hid]
    exact norm_add_sq_le_add_two_inner w₁ w₂
  have hstep2 : ‖w₁‖ ^ 2 ≤ (|β k + γ k / 2| + |γ k / 2|) ^ 2 * ‖x k - p‖ ^ 2 := by
    have htri : ‖w₁‖ ≤ (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ := by
      dsimp only [w₁]
      calc ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T (x k) - p)‖
          ≤ ‖(β k + γ k / 2) • (x k - p)‖ + ‖(γ k / 2) • (T (x k) - p)‖ := norm_add_le _ _
        _ = |β k + γ k / 2| * ‖x k - p‖ + |γ k / 2| * ‖T (x k) - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ := by
            nlinarith [abs_nonneg (γ k / 2), hT_le]
    calc ‖w₁‖ ^ 2 ≤ ((|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (|β k + γ k / 2| + |γ k / 2|) ^ 2 * ‖x k - p‖ ^ 2 := by ring
  linarith

end OneStepEstimates

/-! ### Boundedness Criteria (`prop:xkbounded` & `prop:xkboundedalphak`) -/

section Boundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma isBounded_range_of_sub_bddAbove {x : ℕ → H} {p : H}
    (hbdd : BddAbove (range fun k ↦ ‖x k - p‖)) : IsBounded (range x) := by
  obtain ⟨M, hM⟩ := hbdd
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 M + ‖p‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk : ‖x k - p‖ ≤ max 0 M := (hM (mem_range_self k)).trans (le_max_right 0 M)
  calc ‖x k‖ = ‖(x k - p) + p‖ := by abel_nf
    _ ≤ ‖x k - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ max 0 M + ‖p‖ := add_le_add hk le_rfl

private lemma bddAbove_of_isBoundedUnder_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop f) : BddAbove (range f) := by
  obtain ⟨B, hB⟩ := hbdd
  rw [eventually_map, eventually_atTop] at hB
  obtain ⟨N, hN⟩ := hB
  refine ⟨max B (∑ i ∈ Finset.range N, f i), ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_or_gt N k with hk | hk
  · exact (hN k hk).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun i _ ↦ hf i) (Finset.mem_range.mpr hk)).trans
      (le_max_right _ _)

private lemma term_split_bound {ρ s : ℕ → ℝ} {W : ℝ} (hρ₁ : ∀ k, ρ k ≤ 1)
    (hW : 0 ≤ W) (hs : ∀ k, 0 ≤ s k) (hopt : (∀ k, s k + ρ k ≤ 1) ∨ Summable s) :
    ∃ (c r : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ k, 0 ≤ c k ∧ c k + ρ k ≤ 1) ∧
      (∀ k, 0 ≤ r k) ∧ Summable r ∧ ∀ k, s k * W ≤ c k * C + r k := by
  rcases hopt with hle | hsum
  · exact ⟨s, fun _ ↦ 0, W, hW, fun k ↦ ⟨hs k, hle k⟩, fun _ ↦ le_rfl, summable_zero,
      fun k ↦ by linarith⟩
  · exact ⟨fun _ ↦ 0, fun k ↦ s k * W, 0, le_rfl, fun k ↦ ⟨le_rfl, by simpa using hρ₁ k⟩,
      fun k ↦ mul_nonneg (hs k) hW, hsum.mul_right W, fun k ↦ by ring_nf; exact le_rfl⟩

/-- Sufficient conditions for boundedness of `(x_k)` (``(i)–(iv)), covering
all eight cases of (ii) uniformly. Explicit `IsBoundedUnder (· ≤ ·) atTop` guards protect `limsup`.
-/
theorem isBounded_range_gppaIter {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hcond :
      (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ |β k + γ k / 2| + |γ k / 2|) ∧
        limsup (fun k ↦ |β k + γ k / 2| + |γ k / 2|) atTop < 1 ∧
        BddAbove (range fun k ↦ |α k|) ∧
        BddAbove (range fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1) ∧
        ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∨ Summable fun k ↦ |α k|) ∧
        (((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |δ k| ≤ 1) ∧ BddAbove (range fun k ↦ ‖e k‖)) ∨
          Summable fun k ↦ ‖δ k • e k‖) ∧
        ((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |1 - β k - γ k| ≤ 1) ∨
          Summable fun k ↦ |1 - β k - γ k|)) ∨
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |δ k| ≤ 1) ∧
        BddAbove (range fun k ↦ ‖e k‖) ∧
        Summable (fun k ↦ |1 - β k - γ k - δ k|) ∧
        Summable (fun k ↦ |α k|))) :
    IsBounded (range (gppaIter u A c α β γ δ e x₀)) := by
  obtain ⟨p, hp⟩ := hzer
  let x := gppaIter u A c α β γ δ e x₀
  let ρ : ℕ → ℝ := fun k ↦ |β k + γ k / 2| + |γ k / 2|
  have hρ_nn : ∀ k, 0 ≤ ρ k := fun k ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrec0 : ∀ k, ‖x (k + 1) - p‖ ≤
      ρ k * ‖x k - p‖ + ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ :=
    fun k ↦ norm_gppaIter_succ_sub_le hA hc u α β γ δ e x₀ hp k
  refine isBounded_range_of_sub_bddAbove (p := p) ?_
  rcases hcond with ⟨hρ_bdd, hρ_ls, hα_bdd, hδe_bdd⟩ | ⟨hρ_le1, hα_opt, hδ_opt, hp_opt⟩ |
      ⟨hαρ, hφ_sum, hδe_sum⟩ | ⟨hρδ, he_bdd, hψ_sum, hα_sum⟩
  · obtain ⟨R₀, hR₀⟩ := bddAbove_of_isBoundedUnder_nonneg hρ_nn hρ_bdd
    obtain ⟨A₀, hA₀⟩ := hα_bdd
    obtain ⟨D₀, hD₀⟩ := hδe_bdd
    let B : ℝ := max 0 A₀ * ‖u‖ + max 0 D₀ + (1 + max 0 R₀) * ‖p‖
    have hM_bdd : BddAbove (range fun k ↦ 0 * 0 +
        ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hα_k : |α k| ≤ max 0 A₀ := (hA₀ (mem_range_self k)).trans (le_max_right 0 A₀)
      have hδe_k : ‖δ k • e k‖ ≤ max 0 D₀ := (hD₀ (mem_range_self k)).trans (le_max_right 0 D₀)
      have hρ_k : ρ k ≤ max 0 R₀ := (hR₀ (mem_range_self k)).trans (le_max_right 0 R₀)
      have h1βγ : |1 - β k - γ k| ≤ 1 + max 0 R₀ := by
        have htri : |1 - β k - γ k| ≤ 1 + |-(β k + γ k / 2) + -(γ k / 2)| := by
          calc |1 - β k - γ k|
              = |1 + (-(β k + γ k / 2) + -(γ k / 2))| := by ring_nf
            _ ≤ |1| + |-(β k + γ k / 2) + -(γ k / 2)| := abs_add_le _ _
            _ = 1 + |-(β k + γ k / 2) + -(γ k / 2)| := by rw [abs_one]
        have habs : |-(β k + γ k / 2) + -(γ k / 2)| ≤ ρ k := by
          calc |-(β k + γ k / 2) + -(γ k / 2)|
              ≤ |-(β k + γ k / 2)| + |-(γ k / 2)| := abs_add_le _ _
            _ = ρ k := by simp only [abs_neg, ρ]
        linarith
      have htri : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤ B := by
        have h1 : ‖α k • u‖ ≤ max 0 A₀ * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hα_k (norm_nonneg u)
        have h2 : ‖(1 - β k - γ k) • p‖ ≤ (1 + max 0 R₀) * ‖p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h1βγ (norm_nonneg p)
        calc ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖
            ≤ ‖α k • u + δ k • e k‖ + ‖(1 - β k - γ k) • p‖ := norm_sub_le _ _
          _ ≤ (‖α k • u‖ + ‖δ k • e k‖) + ‖(1 - β k - γ k) • p‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ B := by dsimp only [B]; linarith
      simpa only [mul_zero, zero_add] using htri
    exact seq_rec_bounded_of_limsup_lt_one (fun _ ↦ norm_nonneg _) hρ_nn
      (fun k ↦ by simpa only [mul_zero, add_zero] using hrec0 k) hρ_bdd hρ_ls hM_bdd
  · obtain ⟨c₁, r₁, C₁, hC₁, hc₁, hr₁, hsum₁, hbd₁⟩ :=
      term_split_bound hρ_le1 (norm_nonneg u) (fun _ ↦ abs_nonneg _)
        (hα_opt.imp (fun h k ↦ h k) id)
    obtain ⟨c₂, r₂, C₂, hC₂, hc₂, hr₂, hsum₂, hbd₂⟩ :
        ∃ (c r : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ k, 0 ≤ c k ∧ c k + ρ k ≤ 1) ∧
          (∀ k, 0 ≤ r k) ∧ Summable r ∧ ∀ k, ‖δ k • e k‖ ≤ c k * C + r k := by
      rcases hδ_opt with ⟨hδρ, he_bdd⟩ | hδe_sum
      · obtain ⟨E, hE⟩ := he_bdd
        refine ⟨fun k ↦ |δ k|, fun _ ↦ 0, max 0 E, le_max_left 0 E,
          fun k ↦ ⟨abs_nonneg _, by linarith [hδρ k]⟩, fun _ ↦ le_rfl, summable_zero,
          fun k ↦ ?_⟩
        rw [norm_smul, Real.norm_eq_abs, add_zero]
        exact mul_le_mul_of_nonneg_left
          ((hE (mem_range_self k)).trans (le_max_right 0 E)) (abs_nonneg _)
      · exact ⟨fun _ ↦ 0, fun k ↦ ‖δ k • e k‖, 0, le_rfl,
          fun k ↦ ⟨le_rfl, by simpa using hρ_le1 k⟩, fun _ ↦ norm_nonneg _, hδe_sum,
          fun k ↦ by ring_nf; exact le_rfl⟩
    obtain ⟨c₃, r₃, C₃, hC₃, hc₃, hr₃, hsum₃, hbd₃⟩ :=
      term_split_bound hρ_le1 (norm_nonneg p) (fun _ ↦ abs_nonneg _)
        (hp_opt.imp (fun h k ↦ by linarith [h k]) id)
    let η : ℕ → ℝ := fun k ↦ max (c₁ k) (max (c₂ k) (c₃ k))
    let r : ℕ → ℝ := fun k ↦ r₁ k + r₂ k + r₃ k
    let W : ℝ := C₁ + C₂ + C₃
    have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ le_max_of_le_left (hc₁ k).1
    have hρη : ∀ k, ρ k + η k ≤ 1 := fun k ↦ by
      dsimp only [η]
      rcases le_total (c₂ k) (c₃ k) with h23 | h23
      · rw [max_eq_right h23]
        rcases le_total (c₁ k) (c₃ k) with h13 | h13
        · rw [max_eq_right h13]; linarith [(hc₃ k).2]
        · rw [max_eq_left h13]; linarith [(hc₁ k).2]
      · rw [max_eq_left h23]
        rcases le_total (c₁ k) (c₂ k) with h12 | h12
        · rw [max_eq_right h12]; linarith [(hc₂ k).2]
        · rw [max_eq_left h12]; linarith [(hc₁ k).2]
    have hW_nn : 0 ≤ W := by positivity
    have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ add_nonneg (add_nonneg (hr₁ k) (hr₂ k)) (hr₃ k)
    have hr_sum : Summable fun k ↦ |r k| := by
      simpa only [abs_of_nonneg (hr_nn _)] using (hsum₁.add hsum₂).add hsum₃
    have hrec_comb : ∀ k, ‖x (k + 1) - p‖ ≤ ρ k * ‖x k - p‖ + η k * W + r k := fun k ↦ by
      have hterm : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤ η k * W + r k := by
        have h1 : ‖α k • u‖ ≤ c₁ k * C₁ + r₁ k := by
          rw [norm_smul, Real.norm_eq_abs]; exact hbd₁ k
        have h2 : ‖δ k • e k‖ ≤ c₂ k * C₂ + r₂ k := hbd₂ k
        have h3 : ‖(1 - β k - γ k) • p‖ ≤ c₃ k * C₃ + r₃ k := by
          rw [norm_smul, Real.norm_eq_abs]; exact hbd₃ k
        have htri : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤
            ‖α k • u‖ + ‖δ k • e k‖ + ‖(1 - β k - γ k) • p‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have hc₁η : c₁ k * C₁ ≤ η k * C₁ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hC₁
        have hc₂η : c₂ k * C₂ ≤ η k * C₂ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hC₂
        have hc₃η : c₃ k * C₃ ≤ η k * C₃ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hC₃
        dsimp only [W, r]
        linarith
      linarith [hrec0 k]
    exact seq_rec_bounded_of_le_one (fun _ ↦ norm_nonneg _) hρ_nn hρ_le1 hρη
      (fun _ ↦ hW_nn) ⟨W, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ (Or.inr hr_sum) hrec_comb
  · have hρ_le1 : ∀ k, ρ k ≤ 1 := fun k ↦ by linarith [hαρ k, abs_nonneg (α k)]
    have hrec' : ∀ k, ‖x (k + 1) - p‖ ≤ ρ k * ‖x k - p‖ + |α k| * ‖u - p‖ +
        (|1 - α k - β k - γ k| * ‖p‖ + ‖δ k • e k‖) := fun k ↦ by
      have hid : α k • u + δ k • e k - (1 - β k - γ k) • p =
          α k • (u - p) + (δ k • e k - (1 - α k - β k - γ k) • p) := by module
      have h1 : ‖α k • (u - p)‖ = |α k| * ‖u - p‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖(1 - α k - β k - γ k) • p‖ = |1 - α k - β k - γ k| * ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have htri : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤
          |α k| * ‖u - p‖ + (|1 - α k - β k - γ k| * ‖p‖ + ‖δ k • e k‖) := by
        rw [hid]
        calc ‖α k • (u - p) + (δ k • e k - (1 - α k - β k - γ k) • p)‖
            ≤ ‖α k • (u - p)‖ + ‖δ k • e k - (1 - α k - β k - γ k) • p‖ := norm_add_le _ _
          _ ≤ ‖α k • (u - p)‖ + (‖δ k • e k‖ + ‖(1 - α k - β k - γ k) • p‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ = |α k| * ‖u - p‖ + (|1 - α k - β k - γ k| * ‖p‖ + ‖δ k • e k‖) := by
              rw [h1, h2]; ring
      linarith [hrec0 k]
    have hsum_r : Summable fun k ↦ |(|1 - α k - β k - γ k| * ‖p‖ + ‖δ k • e k‖)| := by
      have hnn : ∀ k, 0 ≤ |1 - α k - β k - γ k| * ‖p‖ + ‖δ k • e k‖ := fun _ ↦ by positivity
      simpa only [abs_of_nonneg (hnn _)] using (hφ_sum.mul_right ‖p‖).add hδe_sum
    exact seq_rec_bounded_of_le_one (fun _ ↦ norm_nonneg _) hρ_nn hρ_le1
      (fun k ↦ by linarith [hαρ k]) (fun _ ↦ norm_nonneg _)
      ⟨‖u - p‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ (Or.inr hsum_r) hrec'
  · obtain ⟨E, hE⟩ := he_bdd
    have hρ_le1 : ∀ k, ρ k ≤ 1 := fun k ↦ by linarith [hρδ k, abs_nonneg (δ k)]
    let E₀ : ℝ := max 0 E + ‖p‖
    have hE₀ : ∀ k, ‖e k - p‖ ≤ E₀ := fun k ↦
      (norm_sub_le (e k) p).trans (add_le_add ((hE (mem_range_self k)).trans
        (le_max_right 0 E)) le_rfl)
    have hrec' : ∀ k, ‖x (k + 1) - p‖ ≤ ρ k * ‖x k - p‖ + |δ k| * ‖e k - p‖ +
        (|1 - β k - γ k - δ k| * ‖p‖ + |α k| * ‖u‖) := fun k ↦ by
      have hid : α k • u + δ k • e k - (1 - β k - γ k) • p =
          δ k • (e k - p) + (α k • u - (1 - β k - γ k - δ k) • p) := by module
      have htri : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤
          |δ k| * ‖e k - p‖ + (|1 - β k - γ k - δ k| * ‖p‖ + |α k| * ‖u‖) := by
        rw [hid]
        calc ‖δ k • (e k - p) + (α k • u - (1 - β k - γ k - δ k) • p)‖
            ≤ ‖δ k • (e k - p)‖ + ‖α k • u - (1 - β k - γ k - δ k) • p‖ := norm_add_le _ _
          _ ≤ ‖δ k • (e k - p)‖ + (‖α k • u‖ + ‖(1 - β k - γ k - δ k) • p‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ = |δ k| * ‖e k - p‖ + (|1 - β k - γ k - δ k| * ‖p‖ + |α k| * ‖u‖) := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_eq_abs]
              ring
      linarith [hrec0 k]
    have hsum_r : Summable fun k ↦ |(|1 - β k - γ k - δ k| * ‖p‖ + |α k| * ‖u‖)| := by
      have hnn : ∀ k, 0 ≤ |1 - β k - γ k - δ k| * ‖p‖ + |α k| * ‖u‖ := fun _ ↦ by positivity
      simpa only [abs_of_nonneg (hnn _)] using (hψ_sum.mul_right ‖p‖).add (hα_sum.mul_right ‖u‖)
    exact seq_rec_bounded_of_le_one (fun _ ↦ norm_nonneg _) hρ_nn hρ_le1
      (fun k ↦ by linarith [hρδ k]) (fun _ ↦ norm_nonneg _)
      ⟨E₀, by rintro _ ⟨k, rfl⟩; exact hE₀ k⟩ (Or.inr hsum_r) hrec'

/-- Boundedness of `(x_k)` under ratio-vanishing errors and residuals
(``): if `zer A ≠ ∅`, `α_k ∈ (0, 1]`,
`α_k + |β_k + γ_k / 2| + |γ_k / 2| ≤ 1`, `(δ_k / α_k) e_k → 0`, and
`(1 - α_k - β_k - γ_k) / α_k → 0`, then `(x_k)` is bounded. -/
theorem isBounded_range_gppaIter_of_pos {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hα_mem : ∀ k, α k ∈ Ioc (0 : ℝ) 1)
    (hαρ : ∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ≤ 1)
    (hδe : Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0))
    (hφ : Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0)) :
    IsBounded (range (gppaIter u A c α β γ δ e x₀)) := by
  obtain ⟨p, hp⟩ := hzer
  let x := gppaIter u A c α β γ δ e x₀
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hδe).cauchySeq.isBounded_range)
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (hφ.cauchySeq.isBounded_range)
  let M : ℝ := max 1 (‖x₀ - p‖ + ‖u - p‖ + max 0 M₁ + max 0 M₂ * ‖p‖)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hx0_le : ‖x 0 - p‖ ≤ M := by
    have : ‖x₀ - p‖ ≤ ‖x₀ - p‖ + ‖u - p‖ + max 0 M₁ + max 0 M₂ * ‖p‖ := by
      linarith [norm_nonneg (u - p), le_max_left (0 : ℝ) M₁,
        mul_nonneg (le_max_left (0 : ℝ) M₂) (norm_nonneg p)]
    exact this.trans (le_max_right 1 _)
  have hterm_le : ∀ k, ‖u - p‖ + ‖(α k)⁻¹ • (δ k • e k)‖ +
      |(1 - α k - β k - γ k) / α k| * ‖p‖ ≤ M := fun k ↦ by
    have h1 : ‖(α k)⁻¹ • (δ k • e k)‖ ≤ max 0 M₁ := by
      have h := hM₁ ‖(α k)⁻¹ • (δ k • e k)‖ (mem_range_self k)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_right 0 M₁)
    have h2 : |(1 - α k - β k - γ k) / α k| ≤ max 0 M₂ := by
      have h := hM₂ ((1 - α k - β k - γ k) / α k) (mem_range_self k)
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_right 0 M₂)
    have h3 : |(1 - α k - β k - γ k) / α k| * ‖p‖ ≤ max 0 M₂ * ‖p‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg p)
    have h4 : ‖u - p‖ + ‖(α k)⁻¹ • (δ k • e k)‖ + |(1 - α k - β k - γ k) / α k| * ‖p‖ ≤
        ‖x₀ - p‖ + ‖u - p‖ + max 0 M₁ + max 0 M₂ * ‖p‖ := by
      linarith [norm_nonneg (x₀ - p)]
    exact h4.trans (le_max_right 1 _)
  have hind : ∀ k : ℕ, ‖x k - p‖ ≤ 2 * M := by
    intro k
    induction k with
    | zero => linarith [hx0_le]
    | succ k ih =>
      have hinner := norm_gppaIter_succ_sub_sq_le_inner hA hc u α β γ δ e x₀ hp k
      have hα_pos : 0 < α k := (hα_mem k).1
      have hα_le1 : α k ≤ 1 := (hα_mem k).2
      have hρ_le : |β k + γ k / 2| + |γ k / 2| ≤ 1 - α k := by linarith [hαρ k]
      have hρ_sq : (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ (1 - α k) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hρ_le 2
      have hvec_eq : α k • u + δ k • e k - (1 - β k - γ k) • p =
          α k • ((u - p) + (α k)⁻¹ • (δ k • e k) - ((1 - α k - β k - γ k) / α k) • p) := by
        rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
          smul_smul, mul_div_cancel₀ _ hα_pos.ne']
        module
      have hcs : ⟪α k • u + δ k • e k - (1 - β k - γ k) • p, x (k + 1) - p⟫_ℝ ≤
          α k * M * ‖x (k + 1) - p‖ := by
        rw [hvec_eq, real_inner_smul_left]
        have hnorm_in :
            ‖(u - p) + (α k)⁻¹ • (δ k • e k) - ((1 - α k - β k - γ k) / α k) • p‖ ≤ M := by
          calc ‖(u - p) + (α k)⁻¹ • (δ k • e k) - ((1 - α k - β k - γ k) / α k) • p‖
              ≤ ‖(u - p) + (α k)⁻¹ • (δ k • e k)‖ + ‖((1 - α k - β k - γ k) / α k) • p‖ :=
                norm_sub_le _ _
            _ ≤ ‖u - p‖ + ‖(α k)⁻¹ • (δ k • e k)‖ + |(1 - α k - β k - γ k) / α k| * ‖p‖ := by
                rw [norm_smul, Real.norm_eq_abs]
                exact add_le_add (norm_add_le _ _) le_rfl
            _ ≤ M := hterm_le k
        have h1 := (real_inner_le_norm _ (x (k + 1) - p)).trans
          (mul_le_mul_of_nonneg_right hnorm_in (norm_nonneg _))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hα_pos.le
      have hx_sq : ‖x (k + 1) - p‖ ^ 2 ≤
          4 * (1 - α k) ^ 2 * M ^ 2 + 2 * α k * M * ‖x (k + 1) - p‖ := by
        have h1 : (|β k + γ k / 2| + |γ k / 2|) ^ 2 * ‖x k - p‖ ^ 2 ≤
            (1 - α k) ^ 2 * (2 * M) ^ 2 :=
          mul_le_mul hρ_sq (pow_le_pow_left₀ (norm_nonneg _) ih 2) (sq_nonneg _)
            (sq_nonneg _)
        linarith
      have hcomp : (‖x (k + 1) - p‖ - α k * M) ^ 2 ≤ ((2 - α k) * M) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hα_le1) hM_pos.le, mul_nonneg hα_pos.le hM_pos.le]
      have hpos2 : 0 ≤ (2 - α k) * M := mul_nonneg (by linarith) hM_pos.le
      nlinarith
  exact isBounded_range_of_sub_bddAbove ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact hind k⟩

end Boundedness

end Papers.arxiv_2110_07015
