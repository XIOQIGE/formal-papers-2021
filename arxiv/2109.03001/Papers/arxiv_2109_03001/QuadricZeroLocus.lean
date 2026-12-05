module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03001.Preliminaries

import Papers.arxiv_2109_03001.HyperboloidZero

/-!
# Common Zeros of Two Quadratic Functions on a Quadric Locus

This module reduces general non-collinear quadratic common-zero existence
(`exists_zero_on_quad_zero_locus`) to the normalized diagonalized hyperboloid zero-finding theorems
in `HyperboloidZero.lean` by orthogonal eigenbasis diagonalization, square completion, and
diagonal rescaling:

1. **Diagonal quadric zero-finding (`exists_zero_on_diag_quad_zero_locus`)**:
   given a nonzero diagonal matrix `Matrix.diagonal ev` and a symmetric matrix `A_u` not collinear
   with `Matrix.diagonal ev`, if `quadFun (Matrix.diagonal ev) l_perp c_perp` vanishes at two points
   where `quadFun A_u a_u c_u` has opposite strict signs, then both quadratic functions vanish at
   a common point.
2. **General quadric zero-finding (`exists_zero_on_quad_zero_locus`)**:
   for symmetric matrices `M_perp ≠ 0` and `M_par` not collinear with `M_perp`, if
   `quadFun M_perp l_perp c_perp` vanishes at `x₁` and `x₂` with
   `quadFun M_par l_par c_par x₁ < 0 < quadFun M_par l_par c_par x₂`, then there exists `x₀`
   where both `quadFun M_perp l_perp c_perp x₀ = 0` and `quadFun M_par l_par c_par x₀ = 0`.

## Main declarations

- `Papers.arxiv_2109_03001.exists_zero_on_diag_quad_zero_locus`: common zero on a diagonalized
  quadric zero locus when `A_u` is not a scalar multiple of `Matrix.diagonal ev`.
- `Papers.arxiv_2109_03001.exists_zero_on_quad_zero_locus`: common zero on a general symmetric
  quadric zero locus when `M_par` is not a scalar multiple of `M_perp`.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 3, Flores-Bazán–Opazo joint-range convexity theorem (`\label{Uconv}`, lines 217–226):
  supports the `(A2)` direction (`d.1 • B ≠ d.2 • A`) of `jointRange_convex_iff`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2109_03001

private lemma quadFun_mulVec_orthogonal {n : Type*} [Fintype n] (U : Matrix n n ℝ)
    (A : Matrix n n ℝ) (a : n → ℝ) (c : ℝ) (u : n → ℝ) :
    quadFun A a c (U *ᵥ u) = quadFun (Uᵀ * A * U) (Uᵀ *ᵥ a) c u := by
  simp only [quadFun_apply]
  have h1 : (U *ᵥ u) ⬝ᵥ A *ᵥ (U *ᵥ u) = u ⬝ᵥ (Uᵀ * A * U) *ᵥ u := by
    calc (U *ᵥ u) ⬝ᵥ A *ᵥ (U *ᵥ u)
        = (A *ᵥ (U *ᵥ u)) ⬝ᵥ (U *ᵥ u) := dotProduct_comm _ _
      _ = ((A * U) *ᵥ u) ⬝ᵥ (U *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ (Uᵀ *ᵥ ((A * U) *ᵥ u)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      _ = u ⬝ᵥ (Uᵀ * A * U) *ᵥ u := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : a ⬝ᵥ (U *ᵥ u) = (Uᵀ *ᵥ a) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  rw [h1, h2]

private lemma exists_zero_on_diag_quad_zero_locus_neg_const {n : Type*} [Fintype n] [DecidableEq n]
    {ev : n → ℝ} {c' : ℝ} (hc' : c' < 0)
    {A_u : Matrix n n ℝ} (hA_u : A_u.IsSymm)
    (hindep : ∀ α : ℝ, A_u ≠ α • Matrix.diagonal ev)
    {a_u : n → ℝ} {c_u : ℝ} {z₁ z₂ : n → ℝ}
    (hz₁ : (∑ i : n, ev i * (z₁ i) ^ 2) + c' = 0)
    (hz₂ : (∑ i : n, ev i * (z₂ i) ^ 2) + c' = 0)
    (hFz₁ : quadFun A_u a_u c_u z₁ < 0) (hFz₂ : 0 < quadFun A_u a_u c_u z₂) :
    ∃ z₀ : n → ℝ,
      (∑ i : n, ev i * (z₀ i) ^ 2) + c' = 0 ∧ quadFun A_u a_u c_u z₀ = 0 := by
  let r : ℝ := -c'
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let scale : n → ℝ := fun i ↦ if ev i = 0 then 1 else Real.sqrt (|ev i| / r)
  have hscale_pos : ∀ i : n, 0 < scale i := fun i ↦ by
    dsimp [scale]
    split_ifs with hi
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hi) hr_pos)
  let invScale : n → ℝ := fun i ↦ (scale i)⁻¹
  let sgn : n → ℝ := fun i ↦ if 0 < ev i then 1 else if ev i < 0 then -1 else 0
  let S_pos : Finset n := Finset.univ.filter fun i ↦ 0 < ev i
  let S_neg : Finset n := Finset.univ.filter fun i ↦ ev i < 0
  let S_zero : Finset n := Finset.univ.filter fun i ↦ ev i = 0
  have hdiag_rel : ∀ i : n, (invScale i) ^ 2 * ev i = r * sgn i := fun i ↦ by
    dsimp [invScale, scale, sgn]
    rcases lt_trichotomy (ev i) 0 with hlt | heq | hgt
    · have hne : ev i ≠ 0 := hlt.ne
      have hnotgt : ¬ (0 < ev i) := not_lt.mpr hlt.le
      simp only [hne, ↓reduceIte, hnotgt, hlt]
      have hsq : Real.sqrt (|ev i| / r) ^ 2 = |ev i| / r :=
        Real.sq_sqrt (div_nonneg (abs_nonneg _) hr_pos.le)
      rw [inv_pow, hsq, abs_of_neg hlt]
      field_simp [hne, hr_pos.ne']
    · simp [heq]
    · have hne : ev i ≠ 0 := hgt.ne'
      simp only [hne, ↓reduceIte, hgt]
      have hsq : Real.sqrt (|ev i| / r) ^ 2 = |ev i| / r :=
        Real.sq_sqrt (div_nonneg (abs_nonneg _) hr_pos.le)
      rw [inv_pow, hsq, abs_of_pos hgt]
      field_simp [hne, hr_pos.ne']
  have hquad_sgn : ∀ w : n → ℝ,
      w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = (∑ i ∈ S_pos, (w i) ^ 2) - ∑ j ∈ S_neg, (w j) ^ 2 := by
    intro w
    simp only [dotProduct, Matrix.mulVec_diagonal, S_pos, S_neg, Finset.sum_filter, sgn]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (ev i) 0 with hlt | heq | hgt
    · have hnotgt : ¬ (0 < ev i) := not_lt.mpr hlt.le
      simp [hnotgt, hlt]; ring
    · simp [heq]
    · simp [hgt, not_lt.mpr hgt.le]; ring
  let D_inv : Matrix n n ℝ := Matrix.diagonal invScale
  let A_w : Matrix n n ℝ := D_inv * A_u * D_inv
  let a_w : n → ℝ := D_inv *ᵥ a_u
  have hA_w_symm : A_w.IsSymm := by
    dsimp [A_w, D_inv]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hA_u.eq, Matrix.mul_assoc]
  have hindep_w : ∀ α : ℝ, A_w ≠ α • Matrix.diagonal sgn := fun α hEq ↦ by
    let D_sc : Matrix n n ℝ := Matrix.diagonal scale
    have hD_mul : D_sc * D_inv = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D_sc, D_inv, invScale, mul_inv_cancel₀ (hscale_pos i).ne']
      · simp [D_sc, D_inv, hij]
    have hD_mul' : D_inv * D_sc = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D_sc, D_inv, invScale, inv_mul_cancel₀ (hscale_pos i).ne']
      · simp [D_sc, D_inv, hij]
    have hA_u_eq : A_u = (α / r) • Matrix.diagonal ev := by
      have h1 : D_sc * A_w * D_sc = A_u := by
        calc D_sc * (D_inv * A_u * D_inv) * D_sc
            = (D_sc * D_inv) * A_u * (D_inv * D_sc) := by simp only [Matrix.mul_assoc]
          _ = A_u := by rw [hD_mul, hD_mul', Matrix.one_mul, Matrix.mul_one]
      rw [← h1, hEq]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D_sc, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        have hrel := hdiag_rel i
        dsimp [invScale] at hrel
        have hsc_ne : scale i ≠ 0 := (hscale_pos i).ne'
        have hrel' : ev i = r * sgn i * (scale i) ^ 2 := by
          calc ev i = (scale i) ^ 2 * ((scale i)⁻¹ ^ 2 * ev i) := by field_simp [hsc_ne]
            _ = (scale i) ^ 2 * (r * sgn i) := by rw [hrel]
            _ = r * sgn i * (scale i) ^ 2 := by ring
        rw [hrel']
        field_simp [hr_pos.ne']
      · simp [D_sc, hij]
    exact hindep (α / r) hA_u_eq
  have hbridge : ∀ w : n → ℝ,
      ((∑ i : n, ev i * ((D_inv *ᵥ w) i) ^ 2) + c' = 0 ↔
        w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = 1) ∧
      quadFun A_u a_u c_u (D_inv *ᵥ w) = quadFun A_w a_w c_u w := fun w ↦ by
    have hq_diag : (∑ i : n, ev i * ((D_inv *ᵥ w) i) ^ 2) =
        r * (w ⬝ᵥ Matrix.diagonal sgn *ᵥ w) := by
      simp only [D_inv, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrel := hdiag_rel i
      calc ev i * (invScale i * w i) ^ 2
          = ((invScale i) ^ 2 * ev i) * (w i) ^ 2 := by ring
        _ = (r * sgn i) * (w i) ^ 2 := by rw [hrel]
        _ = r * (w i * (sgn i * w i)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hq_diag]
      dsimp [r]
      constructor
      · intro h
        have h1 : (-c') * (w ⬝ᵥ Matrix.diagonal sgn *ᵥ w - 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hr_pos.ne')
      · intro h
        rw [h]
        ring
    · have hD_symm : D_inv.IsSymm := Matrix.isSymm_diagonal invScale
      have h1 := quadFun_mulVec_orthogonal D_inv A_u a_u c_u w
      rwa [hD_symm.eq] at h1
  let w₁ : n → ℝ := Matrix.diagonal scale *ᵥ z₁
  let w₂ : n → ℝ := Matrix.diagonal scale *ᵥ z₂
  have hDw₁ : D_inv *ᵥ w₁ = z₁ := by
    ext i
    simp only [w₁, D_inv, Matrix.mulVec_diagonal, invScale]
    rw [← mul_assoc, inv_mul_cancel₀ (hscale_pos i).ne', one_mul]
  have hDw₂ : D_inv *ᵥ w₂ = z₂ := by
    ext i
    simp only [w₂, D_inv, Matrix.mulVec_diagonal, invScale]
    rw [← mul_assoc, inv_mul_cancel₀ (hscale_pos i).ne', one_mul]
  have hw₁ : w₁ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₁ = 1 :=
    (hbridge w₁).1.mp (hDw₁ ▸ hz₁)
  have hw₂ : w₂ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₂ = 1 :=
    (hbridge w₂).1.mp (hDw₂ ▸ hz₂)
  have hFw₁ : quadFun A_w a_w c_u w₁ < 0 := by
    rw [← (hbridge w₁).2, hDw₁]; exact hFz₁
  have hFw₂ : 0 < quadFun A_w a_w c_u w₂ := by
    rw [← (hbridge w₂).2, hDw₂]; exact hFz₂
  have hdisj_pn : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    linarith
  have hS_pos_ne : S_pos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := hw₁
    rw [hquad_sgn, hempty, Finset.sum_empty, zero_sub] at h1
    have hnn : 0 ≤ ∑ j ∈ S_neg, (w₁ j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  have hex_w : ∃ w₀ : n → ℝ,
      w₀ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₀ = 1 ∧ quadFun A_w a_w c_u w₀ = 0 := by
    rcases Nat.eq_or_lt_of_le (Finset.one_le_card.mpr hS_pos_ne) with hcard1 | hcard2
    · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1.symm
      have hi₀_pos : 0 < ev i₀ := by
        have hm : i₀ ∈ S_pos := hi₀_eq ▸ Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hm).2
      have hquad_one : ∀ w : n → ℝ,
          w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = (w i₀) ^ 2 - ∑ j ∈ S_neg, (w j) ^ 2 := fun w ↦ by
        rw [hquad_sgn w, hi₀_eq, Finset.sum_singleton]
      have hi₀_neg : i₀ ∉ S_neg := by
        simp [S_neg, hi₀_pos.le]
      have hi₀_zero : i₀ ∉ S_zero := by
        simp [S_zero, hi₀_pos.ne']
      have hpart : ∀ j : n, j ≠ i₀ → j ∈ S_neg ∨ j ∈ S_zero := fun j hj0 ↦ by
        rcases lt_trichotomy (ev j) 0 with hlt | heq | hgt
        · left; simp [S_neg, hlt]
        · right; simp [S_zero, heq]
        · exfalso
          have hm : j ∈ S_pos := by simp [S_pos, hgt]
          rw [hi₀_eq, Finset.mem_singleton] at hm
          exact hj0 hm
      have hdisj_nz : Disjoint S_neg S_zero := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [S_neg, S_zero, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        linarith
      exact exists_zero_on_diag_hyperboloid_of_one_pos hquad_one hi₀_neg hi₀_zero hpart hdisj_nz
        hA_w_symm hindep_w hw₁ hw₂ hFw₁ hFw₂
    · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard2
      exact exists_zero_on_diag_hyperboloid_of_two_pos hquad_sgn hi₁ hi₂ hne hdisj_pn
        hw₁ hw₂ hFw₁ hFw₂
  obtain ⟨w₀, hw₀_eq, hw₀_zero⟩ := hex_w
  exact ⟨D_inv *ᵥ w₀, (hbridge w₀).1.mpr hw₀_eq, (hbridge w₀).2.trans hw₀_zero⟩

/-- Common zero-finding for a diagonal quadric `quadFun (Matrix.diagonal ev) l_perp c_perp` and a
non-collinear symmetric quadratic function `quadFun A_u a_u c_u`. -/
lemma exists_zero_on_diag_quad_zero_locus {n : Type*} [Fintype n] [DecidableEq n]
    {ev : n → ℝ} (hev : ∃ i, ev i ≠ 0)
    {A_u : Matrix n n ℝ} (hA_u : A_u.IsSymm)
    (hindep : ∀ α : ℝ, A_u ≠ α • Matrix.diagonal ev)
    {l_perp a_u : n → ℝ} {c_perp c_u : ℝ}
    {u₁ u₂ : n → ℝ}
    (hperp1 : quadFun (Matrix.diagonal ev) l_perp c_perp u₁ = 0)
    (hperp2 : quadFun (Matrix.diagonal ev) l_perp c_perp u₂ = 0)
    (hpar1 : quadFun A_u a_u c_u u₁ < 0)
    (hpar2 : 0 < quadFun A_u a_u c_u u₂) :
    ∃ u₀ : n → ℝ,
      quadFun (Matrix.diagonal ev) l_perp c_perp u₀ = 0 ∧ quadFun A_u a_u c_u u₀ = 0 := by
  let shift : n → ℝ := fun i ↦ if ev i = 0 then 0 else l_perp i / (2 * ev i)
  let c' : ℝ := c_perp - ∑ i : n, if ev i = 0 then 0 else (l_perp i) ^ 2 / (4 * ev i)
  let L_zero : (n → ℝ) → ℝ := fun z ↦ ∑ i : n, if ev i = 0 then l_perp i * z i else 0
  have hshift_id : ∀ z : n → ℝ,
      quadFun (Matrix.diagonal ev) l_perp c_perp (z - shift) =
        (∑ i : n, ev i * (z i) ^ 2) + L_zero z + c' := fun z ↦ by
    simp only [quadFun_apply, dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply, L_zero, c']
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← add_sub_assoc, add_sub_right_comm,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [shift]
    by_cases hi : ev i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      field_simp [hi]
      ring
  let a' : n → ℝ := a_u - (2 : ℝ) • (A_u *ᵥ shift)
  let c'_u : ℝ := quadFun A_u a_u c_u (-shift)
  have hpar_shift : ∀ z : n → ℝ, quadFun A_u a_u c_u (z - shift) = quadFun A_u a' c'_u z :=
      fun z ↦ by
    have hsub : z - shift = z + (-shift) := sub_eq_add_neg z shift
    rw [hsub, quadFun_apply, quadFun_apply, quad_add hA_u z (-shift), dotProduct_add]
    simp only [a', c'_u, quadFun_apply, Matrix.mulVec_neg, dotProduct_neg, sub_dotProduct,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (A_u *ᵥ shift) z]
    ring
  let z₁ : n → ℝ := u₁ + shift
  let z₂ : n → ℝ := u₂ + shift
  have hz₁_sub : z₁ - shift = u₁ := add_sub_cancel_right u₁ shift
  have hz₂_sub : z₂ - shift = u₂ := add_sub_cancel_right u₂ shift
  have hz₁_perp : (∑ i : n, ev i * (z₁ i) ^ 2) + L_zero z₁ + c' = 0 := by
    rw [← hshift_id, hz₁_sub]; exact hperp1
  have hz₂_perp : (∑ i : n, ev i * (z₂ i) ^ 2) + L_zero z₂ + c' = 0 := by
    rw [← hshift_id, hz₂_sub]; exact hperp2
  have hz₁_par : quadFun A_u a' c'_u z₁ < 0 := by
    rw [← hpar_shift, hz₁_sub]; exact hpar1
  have hz₂_par : 0 < quadFun A_u a' c'_u z₂ := by
    rw [← hpar_shift, hz₂_sub]; exact hpar2
  by_cases hlin : ∃ k : n, ev k = 0 ∧ l_perp k ≠ 0
  · obtain ⟨k, hevk, hlk⟩ := hlin
    let e_k : n → ℝ := Pi.single k 1
    let base : ℝ → (n → ℝ) := fun t ↦ (1 - t) • z₁ + t • z₂
    let rem : ℝ → ℝ := fun t ↦ (∑ i : n, ev i * (base t i) ^ 2) + L_zero (base t) + c'
    let γ : ℝ → (n → ℝ) := fun t ↦ base t + (-rem t / l_perp k) • e_k
    have hγ_perp : ∀ t : ℝ, (∑ i : n, ev i * (γ t i) ^ 2) + L_zero (γ t) + c' = 0 := fun t ↦ by
      have hq : ∑ i : n, ev i * (γ t i) ^ 2 = ∑ i : n, ev i * (base t i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [hevk]
        · simp [γ, e_k, hik]
      have hL : L_zero (γ t) = L_zero (base t) + (-rem t / l_perp k) * l_perp k := by
        dsimp [L_zero]
        have hsum_ite : (∑ i : n, if i = k then (-rem t / l_perp k) * l_perp k else 0) =
            (-rem t / l_perp k) * l_perp k := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hsum_ite, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp only [hevk, ↓reduceIte, γ, e_k, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]
          ring
        · simp [γ, e_k, hik]
      rw [hq, hL, div_mul_cancel₀ _ hlk]
      dsimp [rem]
      linarith
    have hbase_cont : ∀ i : n, Continuous fun t : ℝ ↦ base t i := fun i ↦ by
      dsimp [base]; fun_prop
    have hrem_cont : Continuous rem := by
      dsimp [rem, L_zero]
      have hsum_cont : ∀ s : Finset n,
          Continuous fun t : ℝ ↦
            (∑ i ∈ s, ev i * (base t i) ^ 2) +
              ∑ i ∈ s, if ev i = 0 then l_perp i * base t i else 0 :=
        fun s ↦ Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ by
          simp only [Finset.sum_insert ha]
          have hterm : Continuous fun t : ℝ ↦
              ev a * (base t a) ^ 2 + if ev a = 0 then l_perp a * base t a else 0 := by
            by_cases hi : ev a = 0
            · simp only [hi, ↓reduceIte]
              exact (continuous_const.mul ((hbase_cont a).pow 2)).add
                (continuous_const.mul (hbase_cont a))
            · simp only [hi, ↓reduceIte]
              exact (continuous_const.mul ((hbase_cont a).pow 2)).add continuous_const
          have heq : (fun t : ℝ ↦
              (ev a * (base t a) ^ 2 + ∑ i ∈ s, ev i * (base t i) ^ 2) +
              ((if ev a = 0 then l_perp a * base t a else 0) +
                ∑ i ∈ s, if ev i = 0 then l_perp i * base t i else 0)) =
              fun t : ℝ ↦
                (ev a * (base t a) ^ 2 + if ev a = 0 then l_perp a * base t a else 0) +
                ((∑ i ∈ s, ev i * (base t i) ^ 2) +
                  ∑ i ∈ s, if ev i = 0 then l_perp i * base t i else 0) := by
            ext t; ring
          rw [heq]
          exact hterm.add ih
      exact (hsum_cont Finset.univ).add continuous_const
    have hγ_cont : Continuous γ := by
      dsimp [γ, base]
      fun_prop
    have hγ0 : γ 0 = z₁ := by
      have hb0 : base 0 = z₁ := by simp [base]
      have hr0 : rem 0 = 0 := by dsimp [rem]; rw [hb0]; exact hz₁_perp
      simp [γ, hb0, hr0]
    have hγ1 : γ 1 = z₂ := by
      have hb1 : base 1 = z₂ := by simp [base]
      have hr1 : rem 1 = 0 := by dsimp [rem]; rw [hb1]; exact hz₂_perp
      simp [γ, hb1, hr1]
    have hcomp : ContinuousOn (quadFun A_u a' c'_u ∘ γ) (Set.Icc 0 1) :=
      (continuous_quadFun A_u a' c'_u).comp_continuousOn hγ_cont.continuousOn
    obtain ⟨t, _, ht⟩ := exists_eq_on_Icc_of_continuous zero_le_one hcomp
      (Or.inl ⟨by simpa [hγ0] using hz₁_par.le, by simpa [hγ1] using hz₂_par.le⟩)
    refine ⟨γ t - shift, ?_, ?_⟩
    · rw [hshift_id]; exact hγ_perp t
    · rw [hpar_shift]; exact ht
  · push Not at hlin
    have hL0 : ∀ z : n → ℝ, L_zero z = 0 := fun z ↦
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : ev i = 0
        · simp [hi, hlin i hi]
        · simp [hi]
    have hz₁_q : (∑ i : n, ev i * (z₁ i) ^ 2) + c' = 0 := by simpa [hL0] using hz₁_perp
    have hz₂_q : (∑ i : n, ev i * (z₂ i) ^ 2) + c' = 0 := by simpa [hL0] using hz₂_perp
    rcases lt_trichotomy c' 0 with hc_lt | hc_eq | hc_gt
    · obtain ⟨z₀, hz₀_q, hz₀_par⟩ := exists_zero_on_diag_quad_zero_locus_neg_const hc_lt
        hA_u hindep hz₁_q hz₂_q hz₁_par hz₂_par
      refine ⟨z₀ - shift, ?_, ?_⟩
      · rw [hshift_id, hL0, add_zero]; exact hz₀_q
      · rw [hpar_shift]; exact hz₀_par
    · rw [hc_eq] at hz₁_q hz₂_q
      let γ : ℝ → (n → ℝ) := fun t ↦
        if t ≤ 1 / 2 then (1 - 2 * t) • z₁ else (2 * t - 1) • z₂
      have hγ_cont : Continuous γ := by
        dsimp [γ]
        refine Continuous.if_le (f' := fun t : ℝ ↦ (1 - 2 * t) • z₁)
          (g' := fun t : ℝ ↦ (2 * t - 1) • z₂) (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) fun t ht ↦ ?_
        have ht_half : t = 1 / 2 := ht
        subst ht_half
        simp
      have hγ_q : ∀ t : ℝ, (∑ i : n, ev i * (γ t i) ^ 2) + 0 = 0 := fun t ↦ by
        dsimp [γ]
        split_ifs
        · simp only [add_zero, Pi.smul_apply, smul_eq_mul]
          have hsum_eq : ∑ i : n, ev i * ((1 - 2 * t) * z₁ i) ^ 2 =
              ∑ i : n, (1 - 2 * t) ^ 2 * (ev i * (z₁ i) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq, ← Finset.mul_sum]
          have hz₁_q' : ∑ i : n, ev i * (z₁ i) ^ 2 = 0 := by simpa using hz₁_q
          rw [hz₁_q', mul_zero]
        · simp only [add_zero, Pi.smul_apply, smul_eq_mul]
          have hsum_eq : ∑ i : n, ev i * ((2 * t - 1) * z₂ i) ^ 2 =
              ∑ i : n, (2 * t - 1) ^ 2 * (ev i * (z₂ i) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq, ← Finset.mul_sum]
          have hz₂_q' : ∑ i : n, ev i * (z₂ i) ^ 2 = 0 := by simpa using hz₂_q
          rw [hz₂_q', mul_zero]
      have hγ0 : γ 0 = z₁ := by dsimp [γ]; rw [ite_eq_left (by norm_num)]; simp
      have hγ1 : γ 1 = z₂ := by dsimp [γ]; rw [ite_eq_right (by norm_num)]; norm_num
      have hcomp : ContinuousOn (quadFun A_u a' c'_u ∘ γ) (Set.Icc 0 1) :=
        (continuous_quadFun A_u a' c'_u).comp_continuousOn hγ_cont.continuousOn
      obtain ⟨t, _, ht⟩ := exists_eq_on_Icc_of_continuous zero_le_one hcomp
        (Or.inl ⟨by simpa [hγ0] using hz₁_par.le, by simpa [hγ1] using hz₂_par.le⟩)
      refine ⟨γ t - shift, ?_, ?_⟩
      · rw [hshift_id, hL0, hc_eq, add_zero]; exact hγ_q t
      · rw [hpar_shift]; exact ht
    · obtain ⟨i_ne, hi_ne⟩ := hev
      have hneg_ev : ∃ i, (-ev) i ≠ 0 := ⟨i_ne, neg_ne_zero.mpr hi_ne⟩
      have hindep_neg : ∀ α : ℝ, A_u ≠ α • Matrix.diagonal (-ev) := fun α hEq ↦ by
        have h1 : A_u = (-α) • Matrix.diagonal ev := by
          ext i j; by_cases hij : i = j <;> simp [hEq, hij, Pi.neg_apply]
        exact hindep (-α) h1
      have hz₁_neg : (∑ i : n, (-ev) i * (z₁ i) ^ 2) + (-c') = 0 := by
        have hsum : ∑ i : n, (-ev) i * (z₁ i) ^ 2 = -(∑ i : n, ev i * (z₁ i) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Pi.neg_apply]
        rw [hsum]; linarith
      have hz₂_neg : (∑ i : n, (-ev) i * (z₂ i) ^ 2) + (-c') = 0 := by
        have hsum : ∑ i : n, (-ev) i * (z₂ i) ^ 2 = -(∑ i : n, ev i * (z₂ i) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Pi.neg_apply]
        rw [hsum]; linarith
      obtain ⟨z₀, hz₀_neg, hz₀_par⟩ := exists_zero_on_diag_quad_zero_locus_neg_const
        (by linarith) hA_u hindep_neg hz₁_neg hz₂_neg hz₁_par hz₂_par
      have hz₀_q : (∑ i : n, ev i * (z₀ i) ^ 2) + c' = 0 := by
        have hsum : ∑ i : n, (-ev) i * (z₀ i) ^ 2 = -(∑ i : n, ev i * (z₀ i) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Pi.neg_apply]
        rw [hsum] at hz₀_neg; linarith
      refine ⟨z₀ - shift, ?_, ?_⟩
      · rw [hshift_id, hL0, add_zero]; exact hz₀_q
      · rw [hpar_shift]; exact hz₀_par

/-- Common zero-finding for two symmetric quadratic functions `quadFun M_perp l_perp c_perp` and
`quadFun M_par l_par c_par` when `M_perp ≠ 0`, `M_par` is not a scalar multiple of `M_perp`, and
`quadFun M_perp l_perp c_perp` vanishes at two points where `quadFun M_par l_par c_par` takes
strictly negative and strictly positive values. -/
theorem exists_zero_on_quad_zero_locus {n : Type*} [Fintype n]
    {M_perp M_par : Matrix n n ℝ} (hM_perp : M_perp.IsSymm) (hM_par : M_par.IsSymm)
    (hM_perp_ne : M_perp ≠ 0)
    (hindep : ∀ α : ℝ, M_par ≠ α • M_perp)
    {l_perp l_par : n → ℝ} {c_perp c_par : ℝ}
    {x₁ x₂ : n → ℝ}
    (hperp1 : quadFun M_perp l_perp c_perp x₁ = 0)
    (hperp2 : quadFun M_perp l_perp c_perp x₂ = 0)
    (hpar1 : quadFun M_par l_par c_par x₁ < 0)
    (hpar2 : 0 < quadFun M_par l_par c_par x₂) :
    ∃ x₀ : n → ℝ,
      quadFun M_perp l_perp c_perp x₀ = 0 ∧ quadFun M_par l_par c_par x₀ = 0 := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM_perp
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : M_perp = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hcoe : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = ev := by ext i; simp [ev]
    have hstar : star (hH.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rwa [hcoe, hstar] at hs
  have hUtMU : Uᵀ * M_perp * U = Matrix.diagonal ev := by
    calc Uᵀ * M_perp * U
        = Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U := by rw [hspec]
      _ = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hev_ne : ∃ i : n, ev i ≠ 0 := by
    by_contra! hall
    have hdiag0 : Matrix.diagonal ev = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    rw [hspec, hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hM_perp_ne
    exact hM_perp_ne rfl
  let A_u : Matrix n n ℝ := Uᵀ * M_par * U
  have hA_u_symm : A_u.IsSymm := by
    dsimp [A_u]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM_par.eq, Matrix.mul_assoc]
  have hindep_u : ∀ α : ℝ, A_u ≠ α • Matrix.diagonal ev := fun α hEq ↦ by
    have h1 : M_par = α • M_perp := by
      calc M_par = (U * Uᵀ) * M_par * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
        _ = U * A_u * Uᵀ := by simp only [A_u, Matrix.mul_assoc]
        _ = U * (α • Matrix.diagonal ev) * Uᵀ := by rw [hEq]
        _ = α • (U * Matrix.diagonal ev * Uᵀ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = α • M_perp := by rw [← hspec]
    exact hindep α h1
  let u₁ : n → ℝ := Uᵀ *ᵥ x₁
  let u₂ : n → ℝ := Uᵀ *ᵥ x₂
  have hUu₁ : U *ᵥ u₁ = x₁ := by
    rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hUu₂ : U *ᵥ u₂ = x₂ := by
    rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hperp1' : quadFun (Matrix.diagonal ev) (Uᵀ *ᵥ l_perp) c_perp u₁ = 0 := by
    rw [← hUtMU, ← quadFun_mulVec_orthogonal, hUu₁]; exact hperp1
  have hperp2' : quadFun (Matrix.diagonal ev) (Uᵀ *ᵥ l_perp) c_perp u₂ = 0 := by
    rw [← hUtMU, ← quadFun_mulVec_orthogonal, hUu₂]; exact hperp2
  have hpar1' : quadFun A_u (Uᵀ *ᵥ l_par) c_par u₁ < 0 := by
    rw [← quadFun_mulVec_orthogonal, hUu₁]; exact hpar1
  have hpar2' : 0 < quadFun A_u (Uᵀ *ᵥ l_par) c_par u₂ := by
    rw [← quadFun_mulVec_orthogonal, hUu₂]; exact hpar2
  obtain ⟨u₀, hu₀_perp, hu₀_par⟩ := exists_zero_on_diag_quad_zero_locus hev_ne hA_u_symm hindep_u
    hperp1' hperp2' hpar1' hpar2'
  refine ⟨U *ᵥ u₀, ?_, ?_⟩
  · rw [quadFun_mulVec_orthogonal, hUtMU]; exact hu₀_perp
  · rw [quadFun_mulVec_orthogonal]; exact hu₀_par

end Papers.arxiv_2109_03001

end
