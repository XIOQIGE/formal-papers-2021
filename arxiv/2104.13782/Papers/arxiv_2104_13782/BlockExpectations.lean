/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "Smoothing Proximal Gradient
   Methods for Nonsmooth Sparsity Constrained Optimization: Optimality Conditions and Global
   Convergence", arXiv:2104.13782 (v5), https://arxiv.org/abs/2104.13782. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13782.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Block Expectations, Spectral Bounds, and Adapted SPGM-BCD Processes (`arxiv-2104.13782` v5)

Uniform block/trajectory measures, block counting, Lemma 4.8 (`lemma:bcd:simple:basic`),
principal-submatrix Hermitian eigenvalues and block-Hessian bounds, Lemma 4.11
(`lemma:condition:constant`), and `IsSPGMBCDProcess` for `arXiv:2104.13782v5`.
-/

public section
noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_13782

section UniformMeasures

/-- Nonemptiness of `Block n k` whenever `k ≤ n`. -/
theorem block_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (Block n k) :=
  let ⟨B₀, _, h⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa)
  ⟨⟨B₀, h⟩⟩

private lemma uniform_count_isProb {α : Type*} [Fintype α] [Nonempty α] :
    @MeasureTheory.IsProbabilityMeasure α ⊤
      ((Fintype.card α : ℝ≥0∞)⁻¹ • @MeasureTheory.Measure.count α ⊤) := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  exact ⟨by rw [smul_apply, smul_eq_mul, ← Finset.coe_univ,
    MeasureTheory.Measure.count_apply_finset, Finset.card_univ, ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.2 Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)]⟩

private lemma uniform_count_integral_eq {α : Type*} [Fintype α] (X : α → ℝ) :
    @MeasureTheory.integral α ℝ _ _ ⊤
        ((Fintype.card α : ℝ≥0∞)⁻¹ • @MeasureTheory.Measure.count α ⊤) X =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, X a := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Uniform probability measure on `Block n k`. -/
@[expose] def uniformBlockMeasure (n k : ℕ) : @MeasureTheory.Measure (Block n k) ⊤ :=
  (Fintype.card (Block n k) : ℝ≥0∞)⁻¹ • @MeasureTheory.Measure.count (Block n k) ⊤
theorem uniformBlockMeasure_def (n k : ℕ) : uniformBlockMeasure n k =
    (Fintype.card (Block n k) : ℝ≥0∞)⁻¹ • @MeasureTheory.Measure.count (Block n k) ⊤ := rfl
theorem uniformBlockMeasure_isProb {n k : ℕ} (hk : k ≤ n) :
    @MeasureTheory.IsProbabilityMeasure (Block n k) ⊤ (uniformBlockMeasure n k) :=
  have _ := block_nonempty hk; uniform_count_isProb
theorem uniformBlockMeasure_integral_eq (n k : ℕ) (X : Block n k → ℝ) :
    MeasureTheory.integral (uniformBlockMeasure n k) X =
      (Fintype.card (Block n k) : ℝ)⁻¹ * ∑ B : Block n k, X B := uniform_count_integral_eq X

/-- Uniform probability measure on `T`-step block-`k` trajectories `Fin T → Block n k`. -/
@[expose] def uniformTrajMeasure (T n k : ℕ) : @MeasureTheory.Measure (Fin T → Block n k) ⊤ :=
  (Fintype.card (Fin T → Block n k) : ℝ≥0∞)⁻¹ •
    @MeasureTheory.Measure.count (Fin T → Block n k) ⊤
theorem uniformTrajMeasure_def (T n k : ℕ) : uniformTrajMeasure T n k =
    (Fintype.card (Fin T → Block n k) : ℝ≥0∞)⁻¹ •
      @MeasureTheory.Measure.count (Fin T → Block n k) ⊤ := rfl
theorem uniformTrajMeasure_isProb {T n k : ℕ} (hk : k ≤ n) :
    @MeasureTheory.IsProbabilityMeasure (Fin T → Block n k) ⊤ (uniformTrajMeasure T n k) :=
  have _ := block_nonempty hk; uniform_count_isProb
theorem uniformTrajMeasure_integral_eq (T n k : ℕ) (X : (Fin T → Block n k) → ℝ) :
    MeasureTheory.integral (uniformTrajMeasure T n k) X =
      (Fintype.card (Fin T → Block n k) : ℝ)⁻¹ * ∑ ω, X ω := uniform_count_integral_eq X

theorem integral_const_traj (T n k : ℕ) (hk : k ≤ n) (c : ℝ) :
    ∫ _ω : Fin T → Block n k, c ∂uniformTrajMeasure T n k = c := by
  have _ := block_nonempty hk
  have hc : (Fintype.card (Fin T → Block n k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  simp only [uniformTrajMeasure_integral_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem integral_mono_traj {T n k : ℕ} {f₁ f₂ : (Fin T → Block n k) → ℝ} (h : ∀ ω, f₁ ω ≤ f₂ ω) :
    ∫ ω, f₁ ω ∂uniformTrajMeasure T n k ≤ ∫ ω, f₂ ω ∂uniformTrajMeasure T n k := by
  simp only [uniformTrajMeasure_integral_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ h ω) (by positivity)

theorem integral_add_traj {T n k : ℕ} (f₁ f₂ : (Fin T → Block n k) → ℝ) :
    ∫ ω, (f₁ ω + f₂ ω) ∂uniformTrajMeasure T n k =
      (∫ ω, f₁ ω ∂uniformTrajMeasure T n k) + ∫ ω, f₂ ω ∂uniformTrajMeasure T n k := by
  simp only [uniformTrajMeasure_integral_eq, Finset.sum_add_distrib, mul_add]

theorem integral_sub_traj {T n k : ℕ} (f₁ f₂ : (Fin T → Block n k) → ℝ) :
    ∫ ω, (f₁ ω - f₂ ω) ∂uniformTrajMeasure T n k =
      (∫ ω, f₁ ω ∂uniformTrajMeasure T n k) - ∫ ω, f₂ ω ∂uniformTrajMeasure T n k := by
  simp only [uniformTrajMeasure_integral_eq, Finset.sum_sub_distrib, mul_sub]

theorem integral_const_mul_traj {T n k : ℕ} (c : ℝ) (f : (Fin T → Block n k) → ℝ) :
    ∫ ω, (c * f ω) ∂uniformTrajMeasure T n k = c * ∫ ω, f ω ∂uniformTrajMeasure T n k := by
  simp only [uniformTrajMeasure_integral_eq, ← Finset.mul_sum]; ring

end UniformMeasures

section BlockCountingAndLemma48

/-- Double counting for `Block n k`: `|{B : Block n k | i ∉ B}| * n = |Block n k| * (n - k)`. -/
theorem card_filter_not_mem_block {n k : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun B : Block n k ↦ i ∉ B.1)).card * n =
      Fintype.card (Block n k) * (n - k) := by
  classical
  let s (j : Fin n) := Finset.univ.filter (fun B : Block n k ↦ j ∉ B.1)
  have hcol (j : Fin n) : (s j).card = (s i).card :=
    let σ := Equiv.swap i j
    have hm {a b : Fin n} (hab : σ a = b) {B : Block n k} (hb : B ∈ s a) :
        ⟨B.1.map σ.toEmbedding, by simp [B.2]⟩ ∈ s b := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun h ↦ let ⟨x, hx, hxq⟩ := Finset.mem_map.1 h
        (Finset.mem_filter.1 hb).2 (σ.injective (hxq.trans hab.symm) ▸ hx)⟩
    Finset.card_bij (fun B _ ↦ ⟨B.1.map σ.toEmbedding, by simp [B.2]⟩)
      (fun _ hb ↦ hm (Equiv.swap_apply_right i j) hb)
      (fun _ _ _ _ h ↦ Subtype.ext <| Finset.map_injective σ.toEmbedding (congrArg Subtype.val h))
      fun B hb ↦ ⟨⟨B.1.map σ.toEmbedding, by simp [B.2]⟩,
        hm (Equiv.swap_apply_left i j) hb, Subtype.ext <| by ext x; simp [σ]⟩
  calc (s i).card * n = ∑ j : Fin n, (s j).card := by simp [hcol, mul_comm]
    _ = ∑ B : Block n k, (Finset.univ.filter (fun j : Fin n ↦ j ∉ B.1)).card := by
        simp only [s, Finset.card_filter]; exact Finset.sum_comm
    _ = Fintype.card (Block n k) * (n - k) := by
        simp [show ∀ B : Block n k, (Finset.univ.filter fun j : Fin n ↦ j ∉ B.1) =
          Finset.univ \ B.1 from fun _ ↦ by ext; simp, Finset.card_sdiff, fun B : Block n k ↦ B.2]

/-- Double counting for `Block n k`: `|{B : Block n k | i ∈ B}| * n = |Block n k| * k`. -/
theorem card_filter_mem_block {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (Finset.univ.filter (fun B : Block n k ↦ i ∈ B.1)).card * n =
      Fintype.card (Block n k) * k := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Block n k))) (p := fun B ↦ i ∈ B.1)
  have hnot := card_filter_not_mem_block (n := n) (k := k) i
  have hmul := congrArg (· * n) hpart; rw [add_mul, Finset.card_univ] at hmul
  have hn : Fintype.card (Block n k) * n =
      Fintype.card (Block n k) * (n - k) + Fintype.card (Block n k) * k := by
    rw [← mul_add, Nat.sub_add_cancel hk]
  omega

/-- **Lemma 4.8, Part 1** (`lemma:bcd:simple:basic`, `main.tex:994-998`). -/
theorem lemma_bcd_simple_basic_inner {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    (Fintype.card (Block n k) : ℝ)⁻¹ * ∑ B : Block n k, ⟪x, blockProj B.1 z⟫ =
      ((k : ℝ) / n) * ⟪x, z⟫ := by
  classical
  have _ := block_nonempty hk
  have hcard : (Fintype.card (Block n k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hinner (B : Block n k) :
      ⟪x, blockProj B.1 z⟫ = ∑ i : Fin n, if i ∈ B.1 then x i * z i else 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockProj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ B.1 <;> simp [hi, mul_comm]
  have hterm (i : Fin n) : (∑ B : Block n k, if i ∈ B.1 then x i * z i else 0) =
      (Fintype.card (Block n k) : ℝ) * ((k : ℝ) / n) * (x i * z i) := by
    have hcnt : ((Finset.univ.filter (fun B : Block n k ↦ i ∈ B.1)).card : ℝ) =
        (Fintype.card (Block n k) : ℝ) * ((k : ℝ) / n) := by
      have hnat := congrArg (Nat.cast (R := ℝ)) (card_filter_mem_block hk i)
      push_cast at hnat; rw [← mul_div_assoc]; exact (eq_div_iff hn0).2 (by linarith)
    have hite : (∑ B : Block n k, if i ∈ B.1 then x i * z i else 0) =
        (∑ B : Block n k, if i ∈ B.1 then (1 : ℝ) else 0) * (x i * z i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun B _ ↦ by by_cases hi : i ∈ B.1 <;> simp [hi]
    rw [hite, Finset.sum_boole, hcnt]
  have hsum : ∑ B : Block n k, ⟪x, blockProj B.1 z⟫ =
      (Fintype.card (Block n k) : ℝ) * ((k : ℝ) / n) * ⟪x, z⟫ := by
    simp_rw [hinner]; rw [Finset.sum_comm]; simp_rw [hterm, ← Finset.mul_sum]
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hsum, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Integral form of Lemma 4.8 (`lemma:bcd:simple:basic`, Part 1). -/
theorem lemma_bcd_simple_basic_inner_integral {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    ∫ B, ⟪x, blockProj B.1 z⟫ ∂uniformBlockMeasure n k = ((k : ℝ) / n) * ⟪x, z⟫ := by
  rw [uniformBlockMeasure_integral_eq, lemma_bcd_simple_basic_inner hn hk x z]

/-- **Lemma 4.8, Part 2** (`lemma:bcd:simple:basic`, `main.tex:994-998`). -/
theorem lemma_bcd_simple_basic_norm_sq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ B, ‖blockProj B.1 x‖ ^ 2 ∂uniformBlockMeasure n k = ((k : ℝ) / n) * ‖x‖ ^ 2 := by
  have hsq (B : Block n k) : ‖blockProj B.1 x‖ ^ 2 = ⟪x, blockProj B.1 x⟫ := by
    rw [← real_inner_self_eq_norm_sq, blockProj_selfAdjoint, blockProj_idem]
  simp_rw [hsq]; rw [lemma_bcd_simple_basic_inner_integral hn hk x x, real_inner_self_eq_norm_sq]

end BlockCountingAndLemma48

section SubmatrixSpectrum

/-- Principal submatrix `M_{B, B}` of an operator `M` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def blockSubmatrix {n : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) : Matrix {i : Fin n // i ∈ B} {i : Fin n // i ∈ B} ℝ :=
  fun i j ↦ ⟪EuclideanSpace.single i.1 1, M (EuclideanSpace.single j.1 1)⟫

@[simp]
theorem blockSubmatrix_apply {n : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (i j : {i : Fin n // i ∈ B}) :
    blockSubmatrix M B i j = ⟪EuclideanSpace.single i.1 1, M (EuclideanSpace.single j.1 1)⟫ := rfl

/-- If `M` is self-adjoint, then `blockSubmatrix M B` is Hermitian. -/
theorem blockSubmatrix_isHermitian {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (B : Finset (Fin n)) : (blockSubmatrix M B).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, blockSubmatrix_apply]
  rw [real_inner_comm, hM]

private def blockEmbed {n : ℕ} (B : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ B}) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if hi : i ∈ B then u ⟨i, hi⟩ else 0)

private lemma blockEmbed_norm_sq {n : ℕ} (B : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ B}) : ‖blockEmbed B u‖ ^ 2 = ‖u‖ ^ 2 := by
  classical
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    blockEmbed]
  calc ∑ i : Fin n, (if hi : i ∈ B then u.ofLp ⟨i, hi⟩ else 0) *
          (if hi : i ∈ B then u.ofLp ⟨i, hi⟩ else 0)
      = ∑ i ∈ B, (if hi : i ∈ B then u.ofLp ⟨i, hi⟩ * u.ofLp ⟨i, hi⟩ else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ B <;> simp [hi]
        · intro i _ hi; simp [hi]
    _ = ∑ i : {j : Fin n // j ∈ B}, u.ofLp i * u.ofLp i := by
        rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

private lemma blockEmbed_eq_sum_single {n : ℕ} (B : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ B}) :
    blockEmbed B u = ∑ j : {i : Fin n // i ∈ B}, u j • EuclideanSpace.single j.1 (1 : ℝ) := by
  classical
  ext i
  change (if hi : i ∈ B then u ⟨i, hi⟩ else 0) =
    (∑ j : {i : Fin n // i ∈ B}, u j • EuclideanSpace.single j.1 (1 : ℝ)).ofLp i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hi : i ∈ B
  · rw [Finset.sum_eq_single ⟨i, hi⟩
      (fun j _ hj ↦ by simp [show i ≠ j.1 from fun h ↦ hj (Subtype.ext h.symm)]) (by simp)]
    simp [hi]
  · rw [Finset.sum_eq_zero (fun j _ ↦ by simp [show i ≠ j.1 from fun h ↦ hi (h ▸ j.2)])]
    simp [hi]

private lemma inner_blockEmbed_spectral {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (B : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ B}) :
    let hH := blockSubmatrix_isHermitian hM B
    ⟪blockEmbed B u, M (blockEmbed B u)⟫ =
      ∑ r : {i : Fin n // i ∈ B}, hH.eigenvalues r * ⟪hH.eigenvectorBasis r, u⟫ ^ 2 := by
  intro hH; let b := hH.eigenvectorBasis
  have hmulVec : ⟪blockEmbed B u, M (blockEmbed B u)⟫ =
      ⟪u, WithLp.toLp 2 (Matrix.mulVec (blockSubmatrix M B) u.ofLp)⟫ := by
    conv_lhs => rw [blockEmbed_eq_sum_single B u]
    rw [map_sum, sum_inner]
    simp_rw [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right,
      ← blockSubmatrix_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hu : u = ∑ r, ⟪b r, u⟫ • b r := (b.sum_repr' u).symm
  have hmul : WithLp.toLp 2 (Matrix.mulVec (blockSubmatrix M B) u.ofLp) =
      ∑ r, (⟪b r, u⟫ * hH.eigenvalues r) • b r := by
    conv_lhs => rw [hu]
    ext i
    change (Matrix.mulVec (blockSubmatrix M B) (∑ r, ⟪b r, u⟫ • b r).ofLp) i =
      (∑ r, (⟪b r, u⟫ * hH.eigenvalues r) • b r).ofLp i
    rw [WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [congrFun (hH.mulVec_eigenvectorBasis r) i]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hmulVec, hmul, inner_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_smul_right, real_inner_comm u (b r)]; ring

/-- Nonemptiness of block coordinates `{i : Fin n // i ∈ B.1}` when `1 ≤ k`. -/
theorem block_mem_nonempty {n k : ℕ} (B : Block n k) (hk : 1 ≤ k) :
    (Finset.univ : Finset {i : Fin n // i ∈ B.1}).Nonempty := by
  have hpos : 0 < B.1.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos; exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩

/-- Maximum eigenvalue of the principal submatrix `M_{BB}` (`main.tex:1051-1052`). -/
@[expose] def blockMaxEig {n k : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (B : Block n k) (hk : 1 ≤ k) : ℝ :=
  Finset.univ.sup' (block_mem_nonempty B hk) (blockSubmatrix_isHermitian hM B.1).eigenvalues

/-- Minimum eigenvalue of the principal submatrix `M_{BB}` (`main.tex:1051-1052`). -/
@[expose] def blockMinEig {n k : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (B : Block n k) (hk : 1 ≤ k) : ℝ :=
  Finset.univ.inf' (block_mem_nonempty B hk) (blockSubmatrix_isHermitian hM B.1).eigenvalues

/-- Maximum over all size-`k` blocks `B` of the largest eigenvalue of `M_{BB}`. -/
@[expose] def maxBlockEig {n k : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (hk : 1 ≤ k) (hkn : k ≤ n) : ℝ :=
  let _ := block_nonempty hkn
  Finset.univ.sup' Finset.univ_nonempty (fun B : Block n k ↦ blockMaxEig M hM B hk)

/-- Minimum over all size-`k` blocks `B` of the smallest eigenvalue of `M_{BB}`. -/
@[expose] def minBlockEig {n k : ℕ} (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (hk : 1 ≤ k) (hkn : k ≤ n) : ℝ :=
  let _ := block_nonempty hkn
  Finset.univ.inf' Finset.univ_nonempty (fun B : Block n k ↦ blockMinEig M hM B hk)

theorem adjoint_comp_selfAdjoint {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (u v : EuclideanSpace ℝ (Fin n)) : ⟪(A.adjoint.comp A) u, v⟫ = ⟪u, (A.adjoint.comp A) v⟫ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

section SpectralConstants
variable {m n k : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (Mt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (hM : ∀ u v, ⟪Mt u, v⟫ = ⟪u, Mt v⟫) (θ₁ θ₂ μ : ℝ) (hk : 1 ≤ k) (hkn : k ≤ n)

/-- Upper block-eigenvalue bound `\overline{\textup{V}}` (`main.tex:1051`). -/
@[expose] def Vup : ℝ := maxBlockEig Mt hM hk hkn
theorem Vup_def : Vup Mt hM hk hkn = maxBlockEig Mt hM hk hkn := rfl
/-- Lower block-eigenvalue bound `\underline{\textup{V}}` (`main.tex:1051`). -/
@[expose] def Vlow : ℝ := minBlockEig Mt hM hk hkn
theorem Vlow_def : Vlow Mt hM hk hkn = minBlockEig Mt hM hk hkn := rfl
/-- Upper block-eigenvalue bound `\overline{\textup{A}}` for `A^\top A` (`main.tex:1052`). -/
@[expose] def Aup : ℝ := maxBlockEig (A.adjoint.comp A) (adjoint_comp_selfAdjoint A) hk hkn
theorem Aup_def :
    Aup A hk hkn = maxBlockEig (A.adjoint.comp A) (adjoint_comp_selfAdjoint A) hk hkn := rfl
/-- Lower block-eigenvalue bound `\underline{\textup{A}}` for `A^\top A` (`main.tex:1052`). -/
@[expose] def Alow : ℝ := minBlockEig (A.adjoint.comp A) (adjoint_comp_selfAdjoint A) hk hkn
theorem Alow_def :
    Alow A hk hkn = minBlockEig (A.adjoint.comp A) (adjoint_comp_selfAdjoint A) hk hkn := rfl
/-- Upper block-Hessian curvature `\overline{\textup{H}}(\mu)` (`main.tex:1053`). -/
@[expose] def Hup : ℝ := (Aup A hk hkn + θ₁) / μ + Vup Mt hM hk hkn + θ₂
theorem Hup_def :
    Hup A Mt hM θ₁ θ₂ μ hk hkn = (Aup A hk hkn + θ₁) / μ + Vup Mt hM hk hkn + θ₂ := rfl
/-- Lower block-Hessian curvature `\underline{\textup{H}}(\mu)` (`main.tex:1053`). -/
@[expose] def Hlow : ℝ := (Alow A hk hkn + θ₁) / μ + Vlow Mt hM hk hkn + θ₂
theorem Hlow_def :
    Hlow A Mt hM θ₁ θ₂ μ hk hkn = (Alow A hk hkn + θ₁) / μ + Vlow Mt hM hk hkn + θ₂ := rfl
/-- Block-Hessian condition number `\kappa(\mu) = \overline{\textup{H}} / \underline{\textup{H}}`
(`main.tex:1053`). -/
@[expose] def kappa : ℝ := Hup A Mt hM θ₁ θ₂ μ hk hkn / Hlow A Mt hM θ₁ θ₂ μ hk hkn
theorem kappa_def : kappa A Mt hM θ₁ θ₂ μ hk hkn =
    Hup A Mt hM θ₁ θ₂ μ hk hkn / Hlow A Mt hM θ₁ θ₂ μ hk hkn := rfl
end SpectralConstants

/-- Rayleigh quotient bounds for any vector `v` supported on block `B`. -/
theorem blockSubmatrix_quad_bounds {n k : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) {B : Block n k} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i, i ∉ B.1 → v i = 0) :
    blockMinEig M hM B hk * ‖v‖ ^ 2 ≤ ⟪v, M v⟫ ∧
      ⟪v, M v⟫ ≤ blockMaxEig M hM B hk * ‖v‖ ^ 2 := by
  let u : EuclideanSpace ℝ {i : Fin n // i ∈ B.1} := WithLp.toLp 2 (fun i ↦ v i.1)
  have heq : blockEmbed B.1 u = v := by
    ext i; by_cases hi : i ∈ B.1 <;> simp [blockEmbed, hi, u, hv i]
  have hspec := inner_blockEmbed_spectral hM B.1 u; rw [heq] at hspec
  set hH := blockSubmatrix_isHermitian hM B.1
  have hsum_sq : ∑ r : {i : Fin n // i ∈ B.1}, ⟪hH.eigenvectorBasis r, u⟫ ^ 2 = ‖v‖ ^ 2 := by
    rw [hH.eigenvectorBasis.sum_sq_inner_right u, ← blockEmbed_norm_sq B.1 u, heq]
  constructor
  · have hle : ∑ r, blockMinEig M hM B hk * ⟪hH.eigenvectorBasis r, u⟫ ^ 2 ≤
        ∑ r, hH.eigenvalues r * ⟪hH.eigenvectorBasis r, u⟫ ^ 2 := Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le (f := hH.eigenvalues) (Finset.mem_univ r))
        (sq_nonneg _)
    rwa [← Finset.mul_sum, hsum_sq, ← hspec] at hle
  · have hle : ∑ r, hH.eigenvalues r * ⟪hH.eigenvectorBasis r, u⟫ ^ 2 ≤
        ∑ r, blockMaxEig M hM B hk * ⟪hH.eigenvectorBasis r, u⟫ ^ 2 := Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' (f := hH.eigenvalues) (Finset.mem_univ r))
        (sq_nonneg _)
    rwa [← Finset.mul_sum, hsum_sq, ← hspec] at hle

/-- `minBlockEig ≤ maxBlockEig` whenever `1 ≤ k ≤ n`. -/
theorem minBlockEig_le_maxBlockEig {n k : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (hk : 1 ≤ k) (hkn : k ≤ n) :
    minBlockEig M hM hk hkn ≤ maxBlockEig M hM hk hkn := by
  obtain ⟨B⟩ := block_nonempty hkn; obtain ⟨⟨i, hi⟩, _⟩ := block_mem_nonempty B hk
  let _ := block_nonempty hkn
  have h1 := Finset.inf'_le (fun B : Block n k ↦ blockMinEig M hM B hk) (Finset.mem_univ B)
  have h2 := Finset.inf'_le (f := (blockSubmatrix_isHermitian hM B.1).eigenvalues)
    (Finset.mem_univ ⟨i, hi⟩)
  have h3 := Finset.le_sup' (f := (blockSubmatrix_isHermitian hM B.1).eigenvalues)
    (Finset.mem_univ ⟨i, hi⟩)
  have h4 := Finset.le_sup' (fun B : Block n k ↦ blockMaxEig M hM B hk) (Finset.mem_univ B)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma eig_eq_rayleigh {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (B : Finset (Fin n)) (r : {i : Fin n // i ∈ B}) :
    let hH := blockSubmatrix_isHermitian hM B; let z := blockEmbed B (hH.eigenvectorBasis r)
    hH.eigenvalues r = ⟪z, M z⟫ ∧ ‖z‖ = 1 := by
  intro hH z
  have hspec := inner_blockEmbed_spectral hM B (hH.eigenvectorBasis r)
  simp_rw [orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal] at hspec
  simp only [ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
  have hnsq : ‖z‖ ^ 2 = 1 := by
    rw [blockEmbed_norm_sq, hH.eigenvectorBasis.orthonormal.norm_eq_one r, one_pow]
  exact ⟨hspec.symm, by nlinarith [norm_nonneg z]⟩

/-- Nonnegativity `0 ≤ \underline{A}` (`main.tex:1055`). -/
theorem zero_le_Alow {m n k : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hk : 1 ≤ k) (hkn : k ≤ n) : 0 ≤ Alow A hk hkn := by
  simp only [Alow_def, minBlockEig, blockMinEig, Finset.le_inf'_iff]; intro B _ r _
  rw [(eig_eq_rayleigh (adjoint_comp_selfAdjoint A) B.1 r).1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Lower spectral bound `V_s ≤ \underline{V}` (`main.tex:1055`). -/
theorem Vs_le_Vlow {n k : ℕ} {Mt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪Mt u, v⟫ = ⟪u, Mt v⟫) {V_s : ℝ}
    (hLow : ∀ u : EuclideanSpace ℝ (Fin n), V_s * ‖u‖ ^ 2 ≤ ⟪u, Mt u⟫)
    (hk : 1 ≤ k) (hkn : k ≤ n) : V_s ≤ Vlow Mt hM hk hkn := by
  simp only [Vlow_def, minBlockEig, blockMinEig, Finset.le_inf'_iff]; intro B _ r _
  obtain ⟨heq, hnorm⟩ := eig_eq_rayleigh hM B.1 r
  have hb := hLow (blockEmbed B.1 ((blockSubmatrix_isHermitian hM B.1).eigenvectorBasis r))
  rwa [hnorm, one_pow, mul_one, ← heq] at hb

/-- Upper spectral bound `\overline{V} ≤ M_s`. -/
theorem Vup_le_Ms {n k : ℕ} {Mt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪Mt u, v⟫ = ⟪u, Mt v⟫) {M_s : ℝ}
    (hUp : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, Mt u⟫ ≤ M_s * ‖u‖ ^ 2)
    (hk : 1 ≤ k) (hkn : k ≤ n) : Vup Mt hM hk hkn ≤ M_s := by
  simp only [Vup_def, maxBlockEig, blockMaxEig, Finset.sup'_le_iff]; intro B _ r _
  obtain ⟨heq, hnorm⟩ := eig_eq_rayleigh hM B.1 r
  have hb := hUp (blockEmbed B.1 ((blockSubmatrix_isHermitian hM B.1).eigenvectorBasis r))
  rwa [hnorm, one_pow, mul_one, ← heq] at hb

private lemma min_le_quad_le_max {n k : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) {B : Block n k} (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i, i ∉ B.1 → v i = 0) :
    minBlockEig M hM hk hkn * ‖v‖ ^ 2 ≤ ⟪v, M v⟫ ∧
      ⟪v, M v⟫ ≤ maxBlockEig M hM hk hkn * ‖v‖ ^ 2 := by
  let _ := block_nonempty hkn
  have hq := blockSubmatrix_quad_bounds hM hk hv; have hsq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le (fun B : Block n k ↦ blockMinEig M hM B hk)
      (Finset.mem_univ B)) hsq).trans hq.1, hq.2.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun B : Block n k ↦ blockMaxEig M hM B hk) (Finset.mem_univ B)) hsq)⟩

/-- Block quadratic form bounds `\underline{H} ‖v‖² ≤ ⟨v, H v⟩ ≤ \overline{H} ‖v‖²`. -/
theorem bcdHessian_block_bounds {m n k : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫) (θ₁ θ₂ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {B : Block n k} (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i, i ∉ B.1 → v i = 0) :
    Hlow A Mtilde hM θ₁ θ₂ μ hk hkn * ‖v‖ ^ 2 ≤ ⟪v, bcdHessian A Mtilde θ₁ θ₂ μ v⟫ ∧
      ⟪v, bcdHessian A Mtilde θ₁ θ₂ μ v⟫ ≤ Hup A Mtilde hM θ₁ θ₂ μ hk hkn * ‖v‖ ^ 2 := by
  have hA := min_le_quad_le_max (adjoint_comp_selfAdjoint A) hk hkn hv
  have hMt := min_le_quad_le_max hM hk hkn hv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, ← Alow_def, ← Aup_def] at hA
  rw [← Vlow_def, ← Vup_def] at hMt; rw [inner_bcdHessian_self, Hlow_def, Hup_def]
  have hμinv : 0 ≤ 1 / μ := by positivity
  exact ⟨by have hm := mul_le_mul_of_nonneg_left (add_le_add_right hA.1 (θ₁ * ‖v‖ ^ 2)) hμinv
            linarith [show ((Alow A hk hkn + θ₁) / μ + Vlow Mtilde hM hk hkn + θ₂) * ‖v‖ ^ 2 =
              (1 / μ) * (Alow A hk hkn * ‖v‖ ^ 2 + θ₁ * ‖v‖ ^ 2) +
                Vlow Mtilde hM hk hkn * ‖v‖ ^ 2 + θ₂ * ‖v‖ ^ 2 by ring],
         by have hm := mul_le_mul_of_nonneg_left (add_le_add_right hA.2 (θ₁ * ‖v‖ ^ 2)) hμinv
            linarith [show ((Aup A hk hkn + θ₁) / μ + Vup Mtilde hM hk hkn + θ₂) * ‖v‖ ^ 2 =
              (1 / μ) * (Aup A hk hkn * ‖v‖ ^ 2 + θ₁ * ‖v‖ ^ 2) +
                Vup Mtilde hM hk hkn * ‖v‖ ^ 2 + θ₂ * ‖v‖ ^ 2 by ring]⟩

private lemma psd_cauchy_schwarz {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hTsym : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) (B : Finset (Fin n))
    (hTnn : ∀ z : EuclideanSpace ℝ (Fin n), (∀ i, i ∉ B → z i = 0) → 0 ≤ ⟪z, T z⟫)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, i ∉ B → x i = 0) (hy : ∀ i, i ∉ B → y i = 0) :
    ⟪x, T y⟫ ^ 2 ≤ ⟪x, T x⟫ * ⟪y, T y⟫ := by
  have hquad (t : ℝ) : 0 ≤ ⟪x, T x⟫ * t ^ 2 + (2 * ⟪x, T y⟫) * t + ⟪y, T y⟫ := by
    have h0 := hTnn (t • x + y) (fun i hi ↦ by simp [hx i hi, hy i hi])
    have hsym : ⟪y, T x⟫ = ⟪x, T y⟫ := by rw [← hTsym y x, real_inner_comm]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hsym] at h0; linarith
  rcases eq_or_lt_of_le (hTnn x hx) with ha0 | hapos
  · by_cases hb0 : ⟪x, T y⟫ = 0
    · simp [← ha0, hb0]
    · have h0 := hquad (-(⟪y, T y⟫ + 1) / (2 * ⟪x, T y⟫)); rw [← ha0, zero_mul, zero_add] at h0
      rw [show (2 * ⟪x, T y⟫) * (-(⟪y, T y⟫ + 1) / (2 * ⟪x, T y⟫)) = -(⟪y, T y⟫ + 1) by
        field_simp [hb0]] at h0; linarith
  · have hmul := mul_le_mul_of_nonneg_left (hquad (-⟪x, T y⟫ / ⟪x, T x⟫)) hapos.le
    have hid : ⟪x, T x⟫ * (⟪x, T x⟫ * (-⟪x, T y⟫ / ⟪x, T x⟫) ^ 2 + 2 * ⟪x, T y⟫ *
        (-⟪x, T y⟫ / ⟪x, T x⟫) + ⟪y, T y⟫) = ⟪x, T x⟫ * ⟪y, T y⟫ - ⟪x, T y⟫ ^ 2 := by
      field_simp [hapos.ne']; ring
    linarith

/-- Operator norm bound for `bcdBlockHessian` whenever `0 < \underline{H}` and `0 < μ`. -/
theorem norm_bcdBlockHessian_le {m n k : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hM : ∀ u v, ⟪Mtilde u, v⟫ = ⟪u, Mtilde v⟫) (θ₁ θ₂ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {B : Block n k} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hHlow : 0 < Hlow A Mtilde hM θ₁ θ₂ μ hk hkn) (v : EuclideanSpace ℝ (Fin n)) :
    ‖bcdBlockHessian A Mtilde θ₁ θ₂ μ B.1 v‖ ≤
      Hup A Mtilde hM θ₁ θ₂ μ hk hkn * ‖blockProj B.1 v‖ := by
  set T := bcdBlockHessian A Mtilde θ₁ θ₂ μ B.1; let u := blockProj B.1 v; let w := T v
  have hTu : T u = w := by simp [w, u, T, bcdBlockHessian_def]
  have hu_supp : ∀ i, i ∉ B.1 → u i = 0 := fun i hi ↦ by simp [u, blockProj_apply, hi]
  have hw_supp : ∀ i, i ∉ B.1 → w i = 0 := fun i hi ↦ by
    simp [w, T, bcdBlockHessian_def, blockProj_apply, hi]
  have hT_bounds (z : EuclideanSpace ℝ (Fin n)) (hz : ∀ i, i ∉ B.1 → z i = 0) :
      0 ≤ ⟪z, T z⟫ ∧ ⟪z, T z⟫ ≤ Hup A Mtilde hM θ₁ θ₂ μ hk hkn * ‖z‖ ^ 2 := by
    have hzproj : blockProj B.1 z = z := by
      ext i; by_cases hi : i ∈ B.1 <;> simp [blockProj_apply, hi, hz i]
    have hb := bcdHessian_block_bounds A hM θ₁ θ₂ hμ hk hkn hz
    rw [inner_bcdBlockHessian, hzproj]
    exact ⟨(mul_nonneg hHlow.le (sq_nonneg _)).trans hb.1, hb.2⟩
  have hHup_nn : 0 ≤ Hup A Mtilde hM θ₁ θ₂ μ hk hkn := by
    have hA := minBlockEig_le_maxBlockEig (A.adjoint.comp A) (adjoint_comp_selfAdjoint A) hk hkn
    have hV := minBlockEig_le_maxBlockEig Mtilde hM hk hkn
    rw [← Alow_def, ← Aup_def] at hA; rw [← Vlow_def, ← Vup_def] at hV
    have hdiv : (Alow A hk hkn + θ₁) / μ ≤ (Aup A hk hkn + θ₁) / μ :=
      div_le_div_of_nonneg_right (by linarith) hμ.le
    rw [Hlow_def] at hHlow; rw [Hup_def]; linarith
  have hcs := psd_cauchy_schwarz T (bcdBlockHessian_selfAdjoint A hM θ₁ θ₂ μ B.1) B.1
    (fun z hz ↦ (hT_bounds z hz).1) hw_supp hu_supp
  conv_lhs at hcs => rw [hTu, real_inner_self_eq_norm_sq]
  have h4 := hcs.trans (mul_le_mul (hT_bounds w hw_supp).2 (hT_bounds u hu_supp).2
    (hT_bounds u hu_supp).1 (mul_nonneg hHup_nn (sq_nonneg _)))
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact mul_nonneg hHup_nn (norm_nonneg _)
  · have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_iff.2 hw0
    have hsq : ‖w‖ ^ 2 ≤ (Hup A Mtilde hM θ₁ θ₂ μ hk hkn * ‖u‖) ^ 2 := by nlinarith
    have hrhs : 0 ≤ Hup A Mtilde hM θ₁ θ₂ μ hk hkn * ‖u‖ := mul_nonneg hHup_nn (norm_nonneg _)
    nlinarith [sq_nonneg (‖w‖ - Hup A Mtilde hM θ₁ θ₂ μ hk hkn * ‖u‖)]

private lemma eig_smul_id {n : ℕ} (c : ℝ)
    (hSym : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u, v⟫ =
        ⟪u, (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫)
    (B : Finset (Fin n)) (r : {i : Fin n // i ∈ B}) :
    (blockSubmatrix_isHermitian hSym B).eigenvalues r = c := by
  obtain ⟨heq, hnorm⟩ := eig_eq_rayleigh hSym B r
  simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] using heq

/-- For `M = c • I_n`, `maxBlockEig` equals `c`. -/
theorem maxBlockEig_smul_id {n k : ℕ} (c : ℝ)
    (hSym : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u, v⟫ =
        ⟪u, (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    maxBlockEig (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) hSym hk hkn = c := by
  refine le_antisymm ?_ ?_
  · simp only [maxBlockEig, blockMaxEig, Finset.sup'_le_iff]
    exact fun B _ r _ ↦ (eig_smul_id c hSym B.1 r).le
  · obtain ⟨B⟩ := block_nonempty hkn; obtain ⟨⟨i, hi⟩, _⟩ := block_mem_nonempty B hk
    let _ := block_nonempty hkn
    have h1 := Finset.le_sup' (f := (blockSubmatrix_isHermitian hSym B.1).eigenvalues)
      (Finset.mem_univ (⟨i, hi⟩ : {j : Fin n // j ∈ B.1}))
    rw [eig_smul_id c hSym B.1 ⟨i, hi⟩] at h1
    exact h1.trans (Finset.le_sup' (fun B : Block n k ↦ blockMaxEig _ hSym B hk)
      (Finset.mem_univ B))

/-- For `M = c • I_n`, `minBlockEig` equals `c`. -/
theorem minBlockEig_smul_id {n k : ℕ} (c : ℝ)
    (hSym : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u, v⟫ =
        ⟪u, (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    minBlockEig (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) hSym hk hkn = c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B⟩ := block_nonempty hkn; obtain ⟨⟨i, hi⟩, _⟩ := block_mem_nonempty B hk
    let _ := block_nonempty hkn
    have h1 := Finset.inf'_le (f := (blockSubmatrix_isHermitian hSym B.1).eigenvalues)
      (Finset.mem_univ (⟨i, hi⟩ : {j : Fin n // j ∈ B.1}))
    rw [eig_smul_id c hSym B.1 ⟨i, hi⟩] at h1
    exact (Finset.inf'_le (fun B : Block n k ↦ blockMinEig _ hSym B hk)
      (Finset.mem_univ B)).trans h1
  · simp only [minBlockEig, blockMinEig, Finset.le_inf'_iff]
    exact fun B _ r _ ↦ (eig_smul_id c hSym B.1 r).ge

end SubmatrixSpectrum

section ConditionNumberLemma

/-- **Lemma 4.11** (`lemma:condition:constant`, `main.tex:1060-1064`). -/
theorem lemma_condition_constant {ε μ θ₁ θ₂ Alow Aup Vlow Vup : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hAl : 0 ≤ Alow) (hVl : 0 ≤ Vlow)
    (h1 : (Aup - Alow * (1 + ε)) / ε ≤ θ₁) (h2 : (Vup - Vlow * (1 + ε)) / ε ≤ θ₂) :
    ((Aup + θ₁) / μ + Vup + θ₂) / ((Alow + θ₁) / μ + Vlow + θ₂) ≤ 1 + ε := by
  have hθ₁' : Aup - Alow * (1 + ε) ≤ θ₁ * ε := (div_le_iff₀ hε).1 h1
  have hθ₂' : Vup - Vlow * (1 + ε) ≤ θ₂ * ε := (div_le_iff₀ hε).1 h2
  have hAdiv : (Aup + θ₁) / μ ≤ (1 + ε) * ((Alow + θ₁) / μ) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hμ.le
  have hden : 0 < (Alow + θ₁) / μ + Vlow + θ₂ := by positivity
  rw [div_le_iff₀ hden]; linarith

/-- Carrier-level **Lemma 4.11** (`lemma:condition:constant`, `main.tex:1060-1064`) bounding
`kappa A Mtilde hM θ₁ θ₂ μ hk hkn ≤ 1 + ε` directly from `Aup`, `Alow`, `Vup`, `Vlow`. -/
theorem lemma_condition_constant_kappa {m n k : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Mt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ u v, ⟪Mt u, v⟫ = ⟪u, Mt v⟫) {ε μ θ₁ θ₂ : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hε : 0 < ε) (hμ : 0 < μ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hVl : 0 ≤ Vlow Mt hM hk hkn)
    (h1 : (Aup A hk hkn - Alow A hk hkn * (1 + ε)) / ε ≤ θ₁)
    (h2 : (Vup Mt hM hk hkn - Vlow Mt hM hk hkn * (1 + ε)) / ε ≤ θ₂) :
    kappa A Mt hM θ₁ θ₂ μ hk hkn ≤ 1 + ε := by
  have hAl : 0 ≤ Alow A hk hkn := zero_le_Alow A hk hkn
  rw [kappa_def, Hup_def, Hlow_def]
  exact lemma_condition_constant hε hμ hθ₁ hθ₂ hAl hVl h1 h2

end ConditionNumberLemma

section SPGMBCDProcess

variable {m n : ℕ}

/-- Adapted `SPGM-BCD` stochastic process over horizon `T` on `Fin T → Block n k`
(`main.tex:991-993`). -/
structure IsSPGMBCDProcess
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s k T : ℕ) (θ₁ θ₂ : ℝ) (μ : ℕ → ℝ)
    (x : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin n))
    (y : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin m)) : Prop where
  mu_pos : ∀ t, 0 < μ t
  mu_antitone : ∀ t, μ (t + 1) ≤ μ t
  x1_const : ∃ x₁, ∀ ω, x 1 ω = x₁
  x1_sparse : ∀ ω, l0Norm (x 1 ω) ≤ s
  y1_init : ∀ ω, y 1 ω = moreauProx h (μ 0) (A (x 1 ω) - b)
  adapted_x : ∀ t, 1 ≤ t → t ≤ T → ∀ ω₁ ω₂ : Fin T → Block n k,
    (∀ j : Fin T, j.1 + 1 < t → ω₁ j = ω₂ j) → x t ω₁ = x t ω₂
  adapted_y : ∀ t, 1 ≤ t → t ≤ T → ∀ ω₁ ω₂ : Fin T → Block n k,
    (∀ j : Fin T, j.1 + 1 < t → ω₁ j = ω₂ j) → y t ω₁ = y t ω₂
  step : ∀ t (ht1 : 1 ≤ t) (htT : t ≤ T) (ω : Fin T → Block n k),
    IsSPGMBCDStep gradF h A b Mtilde s θ₁ θ₂ (μ t) (ω ⟨t - 1, by omega⟩).1
      (x t ω) (y t ω) (x (t + 1) ω) (y (t + 1) ω)

section ProcessLemmas
variable {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
  {Mtilde : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {s k T : ℕ} {θ₁ θ₂ : ℝ} {μ : ℕ → ℝ}
  {x : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin n)}
  {y : ℕ → (Fin T → Block n k) → EuclideanSpace ℝ (Fin m)}

/-- Every iterate `x^t` (`1 ≤ t ≤ T + 1`) of an `SPGM-BCD` process is `s`-sparse. -/
theorem IsSPGMBCDProcess.x_sparse (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1) (ω : Fin T → Block n k) : l0Norm (x t ω) ≤ s := by
  rcases t with _ | _ | r
  · exact absurd ht1 (by omega)
  · exact hp.x1_sparse ω
  · exact (hp.step (r + 1) (by omega) (by omega) ω).2.1

/-- Every iterate `y^t` (`1 ≤ t ≤ T + 1`) satisfies `y^t = \mathbb{P}_{\mu^{t-1}}(A x^t - b)`. -/
theorem IsSPGMBCDProcess.y_eq (hp : IsSPGMBCDProcess gradF h A b Mtilde s k T θ₁ θ₂ μ x y)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1) (ω : Fin T → Block n k) :
    y t ω = moreauProx h (μ (t - 1)) (A (x t ω) - b) := by
  rcases t with _ | _ | r
  · exact absurd ht1 (by omega)
  · simpa using hp.y1_init ω
  · simpa using (hp.step (r + 1) (by omega) (by omega) ω).2.2.2
end ProcessLemmas

private lemma integral_traj_cond_coord {T n k : ℕ} (hk : k ≤ n) (p : Fin T)
    (g : (Fin T → Block n k) → Block n k → ℝ)
    (hg : ∀ ω₁ ω₂ : Fin T → Block n k,
      (∀ j : Fin T, j ≠ p → ω₁ j = ω₂ j) → ∀ B, g ω₁ B = g ω₂ B) :
    ∫ ω, g ω (ω p) ∂uniformTrajMeasure T n k =
      ∫ ω, (∫ B, g ω B ∂uniformBlockMeasure n k) ∂uniformTrajMeasure T n k := by
  obtain ⟨T', hT⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos p).ne'
  subst hT; have _ := block_nonempty hk
  have hcardB : (Fintype.card (Block n k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  let e := Fin.insertNthEquiv (fun _ : Fin (T' + 1) ↦ Block n k) p
  have he_same (B : Block n k) (ψ : Fin T' → Block n k) : (e (B, ψ)) p = B := by dsimp [e]; simp
  have he_indep (B₀ B₁ B : Block n k) (ψ : Fin T' → Block n k) :
      g (e (B₀, ψ)) B = g (e (B₁, ψ)) B := by
    refine hg _ _ (fun j hj ↦ ?_) B
    rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨q, rfl⟩
    · exact absurd rfl hj
    · dsimp [e]; simp [Fin.insertNth_apply_succAbove]
  rw [uniformTrajMeasure_integral_eq, uniformTrajMeasure_integral_eq]; congr 1
  have hlhs : (∑ ω : Fin (T' + 1) → Block n k, g ω (ω p)) =
      ∑ B : Block n k, ∑ ψ : Fin T' → Block n k, g (e (B, ψ)) B := by
    rw [← Fintype.sum_equiv e (fun z ↦ g (e z) ((e z) p)) (fun ω ↦ g ω (ω p)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun ψ _ ↦ by rw [he_same]
  rw [hlhs]; simp_rw [uniformBlockMeasure_integral_eq, ← Finset.mul_sum]
  rw [← Fintype.sum_equiv e (fun z ↦ ∑ B : Block n k, g (e z) B)
    (fun ω ↦ ∑ B : Block n k, g ω B) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hswap : (∑ B₀ : Block n k, ∑ ψ : Fin T' → Block n k, ∑ B : Block n k, g (e (B₀, ψ)) B) =
      ∑ _B₀ : Block n k, ∑ B : Block n k, ∑ ψ : Fin T' → Block n k, g (e (B, ψ)) B := by
    refine Finset.sum_congr rfl fun B₀ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun ψ _ ↦ he_indep B₀ B B ψ
  rw [hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcardB, one_mul]

/-- **Conditional-Expectation Tower Identity**: if `g ω B` depends on `ω` only through blocks
strictly prior to `t` (`j + 1 < t`), then taking the full trajectory expectation of
`g ω (ω (t - 1))` equals the trajectory expectation of the conditional uniform block integral. -/
theorem integral_traj_cond_block {T n k : ℕ} (hk : k ≤ n) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) (g : (Fin T → Block n k) → Block n k → ℝ)
    (hg : ∀ ω₁ ω₂ : Fin T → Block n k,
      (∀ j : Fin T, j.1 + 1 < t → ω₁ j = ω₂ j) → ∀ B, g ω₁ B = g ω₂ B) :
    ∫ ω, g ω (ω ⟨t - 1, by omega⟩) ∂uniformTrajMeasure T n k =
      ∫ ω, (∫ B, g ω B ∂uniformBlockMeasure n k) ∂uniformTrajMeasure T n k := by
  refine integral_traj_cond_coord hk ⟨t - 1, by omega⟩ g fun ω₁ ω₂ hω B ↦ ?_
  refine hg ω₁ ω₂ (fun j hj ↦ hω j ?_) B
  intro hEq; have hval : j.1 = t - 1 := congrArg Fin.val hEq; omega

end SPGMBCDProcess

end Papers.arxiv_2104_13782
