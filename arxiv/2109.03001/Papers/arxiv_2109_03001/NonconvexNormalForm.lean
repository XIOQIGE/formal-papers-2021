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

import Papers.arxiv_2109_03001.BlockSchur
import Papers.arxiv_2109_03001.HyperboloidZero
import Papers.arxiv_2109_03001.JointRangeConvexity

/-!
# Nonconvex Joint-Range Normal Form and Simultaneous Unboundedness

This module formalizes the rank-two normal form of a nonconvex planar quadratic joint range and
the resulting dichotomy between the rank-one parabolic case (`p = 0`) and simultaneous unboundedness
below (`p ≥ 1`) used in the proof of the unified alternative lemma in `arXiv:2109.03001v1`, proved
under standard Lean axioms:

1. **Normal form of nonconvex joint ranges (`nonconvex_jointRange_normal_form`)**:
   whenever `jointRange (quadFun A a p₀) (quadFun B b q₀)` fails to be convex for symmetric
   `A, B : Matrix n n ℝ`, there exist orthogonal nonzero directions `d, dPerp : ℝ × ℝ`, an offset
   `k : ℝ × ℝ`, an integer `p` with `p + 1 ≤ Fintype.card n`, scalars `t₁, t₂` with `t₂ ≠ 0`,
   and a surjective coordinate map `coord : (n → ℝ) → (Fin p → ℝ) × ℝ` putting
   `(quadFun A a p₀ x, quadFun B b q₀ x)` into rank-two normal form of signature `(p, 1)`.
2. **Simultaneous unboundedness below (`exists_quadFun_lt_of_normal_form_pos`)**:
   for any rank-two normal form with `1 ≤ p`, both quadratic functions are simultaneously
   unbounded below (`∀ M₁ M₂ : ℝ, ∃ x, quadFun A a p₀ x < M₁ ∧ quadFun B b q₀ x < M₂`).
3. **Nonconvex joint-range dichotomy (`not_convex_jointRange_dichotomy`)**:
   every nonconvex joint range of symmetric quadratic functions either reduces to a univariate
   parabolic parameterization (`p = 0`) or is simultaneously unbounded below (`p ≥ 1`).

## Main declarations

- `Papers.arxiv_2109_03001.nonconvex_jointRange_normal_form`: rank-two signature `(p, 1)` normal
  form for nonconvex planar quadratic joint ranges.
- `Papers.arxiv_2109_03001.exists_quadFun_lt_of_normal_form_pos`: simultaneous unboundedness
  below when `1 ≤ p`.
- `Papers.arxiv_2109_03001.not_convex_jointRange_dichotomy`: dichotomy between the `p = 0`
  parabolic case and `p ≥ 1` simultaneous unboundedness.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 3, nonconvex normal form (`\label{fgy}`–`\label{yt}`, lines 291–300):
  `nonconvex_jointRange_normal_form`.
- Section 3, simultaneous unboundedness and nonconvex dichotomy (`\label{inffg}`, lines 306–361):
  `exists_quadFun_lt_of_normal_form_pos`, `not_convex_jointRange_dichotomy`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2109_03001

private lemma householder_fin_exists {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) :
    ∃ (t₁ : ℝ) (H : Matrix (Fin p) (Fin p) ℝ),
      H.IsSymm ∧
      H * H = 1 ∧
      ∀ y : Fin p → ℝ,
        (∑ i : Fin p, ((H *ᵥ y) i) ^ 2) = (∑ i : Fin p, (y i) ^ 2) ∧
        c ⬝ᵥ (H *ᵥ y) = t₁ * y ⟨0, hp⟩ := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  let e₀ : Fin p → ℝ := Pi.single i₀ 1
  by_cases hc0 : c = 0
  · refine ⟨0, 1, Matrix.isSymm_one, Matrix.mul_one 1, fun y ↦ ?_⟩
    simp [hc0]
  · let nsq : ℝ := ∑ i : Fin p, (c i) ^ 2
    have hnsq_pos : 0 < nsq := by
      have hne_i : ∃ i : Fin p, c i ≠ 0 := by
        by_contra! hall; exact hc0 (funext hall)
      obtain ⟨i, hi⟩ := hne_i
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i))
    let r : ℝ := Real.sqrt nsq
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnsq_pos
    have hr_sq : r ^ 2 = nsq := Real.sq_sqrt hnsq_pos.le
    by_cases hce : c = r • e₀
    · refine ⟨r, 1, Matrix.isSymm_one, Matrix.mul_one 1, fun y ↦ ?_⟩
      refine ⟨Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.one_mulVec], ?_⟩
      rw [Matrix.one_mulVec, hce, smul_dotProduct, smul_eq_mul]
      have he0y : e₀ ⬝ᵥ y = y i₀ := by simp [e₀]
      rw [he0y]
    · let v : Fin p → ℝ := c - r • e₀
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hce
      have hvv_pos : 0 < v ⬝ᵥ v := by
        have hne_i : ∃ i : Fin p, v i ≠ 0 := by
          by_contra! hall; exact hv_ne (funext hall)
        obtain ⟨i, hi⟩ := hne_i
        have hterm : 0 < v i * v i := mul_self_pos.mpr hi
        exact lt_of_lt_of_le hterm
          (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
      have hcc : c ⬝ᵥ c = r ^ 2 := by
        rw [hr_sq]
        simp only [dotProduct, nsq, sq]
      have hce0 : c ⬝ᵥ e₀ = c i₀ := by simp [e₀]
      have he0e0 : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
      have hvv_rel : v ⬝ᵥ v = -2 * (v ⬝ᵥ (r • e₀)) := by
        dsimp [v]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hcc, hce0, he0e0, dotProduct_comm e₀ c]
        ring
      let H : Matrix (Fin p) (Fin p) ℝ := 1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v
      have hH_symm : H.IsSymm := by
        ext i j
        simp only [H, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.transpose_vecMulVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
      have hH_apply : ∀ y : Fin p → ℝ, H *ᵥ y = y - (2 * (v ⬝ᵥ y) / (v ⬝ᵥ v)) • v := fun y ↦ by
        have hvy : Matrix.vecMulVec v v *ᵥ y = (v ⬝ᵥ y) • v := by
          ext i
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        ext i
        simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hvy,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hHH_vec : ∀ y : Fin p → ℝ, H *ᵥ (H *ᵥ y) = y := fun y ↦ by
        rw [hH_apply, hH_apply]
        have hv_sub : v ⬝ᵥ (y - (2 * (v ⬝ᵥ y) / (v ⬝ᵥ v)) • v) = -(v ⬝ᵥ y) := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          field_simp [hvv_pos.ne']
          ring
        rw [hv_sub]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hHH : H * H = 1 := by
        ext i j
        have hcol := congrFun (hHH_vec (Pi.single j 1)) i
        rw [Matrix.mulVec_mulVec] at hcol
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
          Pi.single_apply, Matrix.one_apply, eq_comm] at hcol ⊢
        exact hcol
      have hH_re : H *ᵥ (r • e₀) = c := by
        rw [hH_apply]
        have hcoef : 2 * (v ⬝ᵥ (r • e₀)) / (v ⬝ᵥ v) = -1 := by
          rw [hvv_rel]
          have hne_vr : v ⬝ᵥ (r • e₀) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hvv_rel
            linarith
          field_simp [hne_vr]
        rw [hcoef]
        ext i
        simp [v]
      have hH_c : H *ᵥ c = r • e₀ := by
        rw [← hH_re, hHH_vec]
      have hH_adj : ∀ x y : Fin p → ℝ, (H *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (H *ᵥ y) := by
        intro x y
        simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym := congrFun (congrFun hH_symm.eq j) i
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym]
        ring
      refine ⟨r, H, hH_symm, hHH, fun y ↦ ⟨?_, ?_⟩⟩
      · have hnorm_eq : (H *ᵥ y) ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ y := by
          calc (H *ᵥ y) ⬝ᵥ (H *ᵥ y)
              = y ⬝ᵥ (H *ᵥ (H *ᵥ y)) := hH_adj y (H *ᵥ y)
            _ = y ⬝ᵥ y := by rw [hHH_vec]
        simpa [dotProduct, sq] using hnorm_eq
      · calc c ⬝ᵥ (H *ᵥ y)
            = (H *ᵥ y) ⬝ᵥ c := dotProduct_comm _ _
          _ = y ⬝ᵥ (H *ᵥ c) := hH_adj y c
          _ = (H *ᵥ c) ⬝ᵥ y := dotProduct_comm _ _
          _ = (r • e₀) ⬝ᵥ y := by rw [hH_c]
          _ = r * y i₀ := by simp [e₀]

private lemma norm_sq_pos_of_ne_zero' {d : ℝ × ℝ} (hd : d ≠ 0) :
    0 < d.1 ^ 2 + d.2 ^ 2 := by
  by_cases h1 : d.1 = 0
  · have h2 : d.2 ≠ 0 := fun h2 ↦ hd (Prod.ext h1 h2)
    positivity
  · positivity

private lemma orthog_basis_inj' {d : ℝ × ℝ} (hd : d ≠ 0) {r₁ s₁ r₂ s₂ : ℝ}
    (h : r₁ • d + s₁ • (-d.2, d.1) = r₂ • d + s₂ • (-d.2, d.1)) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hnd : 0 < d.1 ^ 2 + d.2 ^ 2 := norm_sq_pos_of_ne_zero' hd
  have h1 : r₁ * d.1 - s₁ * d.2 = r₂ * d.1 - s₂ * d.2 := by
    have := congrArg Prod.fst h
    simpa [sub_eq_add_neg] using this
  have h2 : r₁ * d.2 + s₁ * d.1 = r₂ * d.2 + s₂ * d.1 := by
    have := congrArg Prod.snd h
    simpa using this
  refine ⟨?_, ?_⟩
  · have hr : (r₁ - r₂) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by
      calc (r₁ - r₂) * (d.1 ^ 2 + d.2 ^ 2)
          = ((r₁ * d.1 - s₁ * d.2) - (r₂ * d.1 - s₂ * d.2)) * d.1 +
              ((r₁ * d.2 + s₁ * d.1) - (r₂ * d.2 + s₂ * d.1)) * d.2 := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hnd.ne')
  · have hs : (s₁ - s₂) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by
      calc (s₁ - s₂) * (d.1 ^ 2 + d.2 ^ 2)
          = -((r₁ * d.1 - s₁ * d.2) - (r₂ * d.1 - s₂ * d.2)) * d.2 +
              ((r₁ * d.2 + s₁ * d.1) - (r₂ * d.2 + s₂ * d.1)) * d.1 := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hnd.ne')

private lemma colinear_complete_square' {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} (p₀ q₀ : ℝ) {d : ℝ × ℝ} (hd : d ≠ 0)
    (hcol : d.1 • B = d.2 • A)
    (hker : ∀ x : n → ℝ, A *ᵥ x = 0 → B *ᵥ x = 0 → linearPart a b x = 0) :
    ∃ (Q : Matrix n n ℝ) (β x_c : n → ℝ) (k : ℝ × ℝ),
      Q.IsSymm ∧
      (∀ x : n → ℝ, homogPart A B x = (x ⬝ᵥ Q *ᵥ x) • d) ∧
      (∀ x : n → ℝ, Q *ᵥ x = 0 → β ⬝ᵥ x = 0) ∧
      (∀ x : n → ℝ, d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x) ↔ β ⬝ᵥ x = 0) ∧
      (∀ z : n → ℝ,
        (quadFun A a p₀ (z - x_c), quadFun B b q₀ (z - x_c)) =
          (z ⬝ᵥ Q *ᵥ z) • d + (β ⬝ᵥ z) • (-d.2, d.1) + k) := by
  classical
  let nd : ℝ := d.1 ^ 2 + d.2 ^ 2
  have hnd : 0 < nd := norm_sq_pos_of_ne_zero' hd
  let Q : Matrix n n ℝ := (d.1 / nd) • A + (d.2 / nd) • B
  have hQ : Q.IsSymm := (hA.smul (d.1 / nd)).add (hB.smul (d.2 / nd))
  have hAQ : A = d.1 • Q := by
    have h1 : d.1 • ((d.2 / nd) • B) = ((d.2 ^ 2) / nd) • A := by
      calc d.1 • ((d.2 / nd) • B)
          = (d.2 / nd) • (d.1 • B) := smul_comm _ _ _
        _ = (d.2 / nd) • (d.2 • A) := by rw [hcol]
        _ = ((d.2 ^ 2) / nd) • A := by rw [smul_smul]; congr 1; ring
    calc A
        = ((d.1 ^ 2 + d.2 ^ 2) / nd) • A := by
            rw [div_self hnd.ne', one_smul]
      _ = ((d.1 ^ 2) / nd) • A + ((d.2 ^ 2) / nd) • A := by
            rw [add_div, add_smul]
      _ = d.1 • Q := by
            dsimp [Q]; rw [smul_add, h1, smul_smul]; congr 2; ring
  have hBQ : B = d.2 • Q := by
    have h1 : d.2 • ((d.1 / nd) • A) = ((d.1 ^ 2) / nd) • B := by
      calc d.2 • ((d.1 / nd) • A)
          = (d.1 / nd) • (d.2 • A) := smul_comm _ _ _
        _ = (d.1 / nd) • (d.1 • B) := by rw [← hcol]
        _ = ((d.1 ^ 2) / nd) • B := by rw [smul_smul]; congr 1; ring
    calc B
        = ((d.1 ^ 2 + d.2 ^ 2) / nd) • B := by
            rw [div_self hnd.ne', one_smul]
      _ = ((d.1 ^ 2) / nd) • B + ((d.2 ^ 2) / nd) • B := by
            rw [add_div, add_smul]
      _ = d.2 • Q := by
            dsimp [Q]; rw [smul_add, h1, smul_smul]; congr 2; ring
  have hhomog : ∀ x : n → ℝ, homogPart A B x = (x ⬝ᵥ Q *ᵥ x) • d := fun x ↦ by
    ext
    · simp only [homogPart_apply, Prod.smul_fst, smul_eq_mul]
      conv_lhs => rw [hAQ]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    · simp only [homogPart_apply, Prod.smul_snd, smul_eq_mul]
      conv_lhs => rw [hBQ]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  let α : n → ℝ := (d.1 / nd) • a + (d.2 / nd) • b
  let β : n → ℝ := (-d.2 / nd) • a + (d.1 / nd) • b
  have hlin : ∀ x : n → ℝ, linearPart a b x = (α ⬝ᵥ x) • d + (β ⬝ᵥ x) • (-d.2, d.1) := fun x ↦ by
    ext
    · simp only [linearPart_apply, α, β, add_dotProduct, smul_dotProduct, Prod.fst_add,
        Prod.smul_fst, smul_eq_mul]
      have h1 : (((d.1 / nd) * (a ⬝ᵥ x) + (d.2 / nd) * (b ⬝ᵥ x)) * d.1 +
          ((-d.2 / nd) * (a ⬝ᵥ x) + (d.1 / nd) * (b ⬝ᵥ x)) * (-d.2)) =
          ((d.1 ^ 2 + d.2 ^ 2) / nd) * (a ⬝ᵥ x) := by ring
      rw [h1, div_self hnd.ne', one_mul]
    · simp only [linearPart_apply, α, β, add_dotProduct, smul_dotProduct, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul]
      have h2 : (((d.1 / nd) * (a ⬝ᵥ x) + (d.2 / nd) * (b ⬝ᵥ x)) * d.2 +
          ((-d.2 / nd) * (a ⬝ᵥ x) + (d.1 / nd) * (b ⬝ᵥ x)) * d.1) =
          ((d.1 ^ 2 + d.2 ^ 2) / nd) * (b ⬝ᵥ x) := by ring
      rw [h2, div_self hnd.ne', one_mul]
  have hβ_iff : ∀ x : n → ℝ, d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x) ↔ β ⬝ᵥ x = 0 := fun x ↦ by
    have hcalc : nd * (β ⬝ᵥ x) = d.1 * (b ⬝ᵥ x) - d.2 * (a ⬝ᵥ x) := by
      simp only [β, add_dotProduct, smul_dotProduct, smul_eq_mul]
      field_simp [hnd.ne']; ring
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : nd * (β ⬝ᵥ x) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hnd.ne'
    · rw [h, mul_zero] at hcalc; linarith
  have hkerQ : ∀ x : n → ℝ, Q *ᵥ x = 0 → α ⬝ᵥ x = 0 ∧ β ⬝ᵥ x = 0 := fun x hxQ ↦ by
    have hxA : A *ᵥ x = 0 := by rw [hAQ, Matrix.smul_mulVec, hxQ, smul_zero]
    have hxB : B *ᵥ x = 0 := by rw [hBQ, Matrix.smul_mulVec, hxQ, smul_zero]
    have h0 := hker x hxA hxB
    rw [linearPart_apply] at h0
    have ha0 : a ⬝ᵥ x = 0 := congrArg Prod.fst h0
    have hb0 : b ⬝ᵥ x = 0 := congrArg Prod.snd h0
    refine ⟨?_, ?_⟩ <;> simp [α, β, add_dotProduct, smul_dotProduct, ha0, hb0]
  have hα_range : (1 / 2 : ℝ) • α ∈ Set.range Q.mulVec := by
    let hH := Matrix.isHermitian_iff_isSymm.mpr hQ
    have hEq : Q + (0 : ℝ) • (1 : Matrix n n ℝ) = Q := by simp
    rw [← hEq, mem_range_add_smul_one_mulVec_iff hQ 0]
    intro i hi
    have hev : hH.eigenvalues i = 0 := by linarith
    let v : n → ℝ := ⇑(hH.eigenvectorBasis i)
    have hQv : Q *ᵥ v = 0 := by rw [hH.mulVec_eigenvectorBasis i, hev, zero_smul]
    rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, star_trivial, smul_dotProduct, (hkerQ v hQv).1, smul_zero]
  obtain ⟨x_c, hxc⟩ := hα_range
  let k : ℝ × ℝ := (p₀, q₀) - (x_c ⬝ᵥ Q *ᵥ x_c) • d - (β ⬝ᵥ x_c) • (-d.2, d.1)
  refine ⟨Q, β, x_c, k, hQ, hhomog, fun x hxQ ↦ (hkerQ x hxQ).2, hβ_iff, fun z ↦ ?_⟩
  rw [quadFun_pair_eq, hhomog (z - x_c), hlin (z - x_c)]
  have hzx : z ⬝ᵥ Q *ᵥ x_c = (1 / 2 : ℝ) * (α ⬝ᵥ z) := by
    rw [hxc, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hxx : x_c ⬝ᵥ Q *ᵥ x_c = (1 / 2 : ℝ) * (α ⬝ᵥ x_c) := by
    rw [hxc, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hquad_id : (z - x_c) ⬝ᵥ Q *ᵥ (z - x_c) + α ⬝ᵥ (z - x_c) =
      z ⬝ᵥ Q *ᵥ z - x_c ⬝ᵥ Q *ᵥ x_c := by
    rw [quad_sub hQ z x_c, dotProduct_sub, hzx, hxx]; ring
  have hlin_id : β ⬝ᵥ (z - x_c) = β ⬝ᵥ z - β ⬝ᵥ x_c := dotProduct_sub β z x_c
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, k, hlin_id]
    have := congrArg (· * d.1) hquad_id; linarith
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, k, hlin_id]
    have := congrArg (· * d.2) hquad_id; linarith

/-! ### Normal Form and Simultaneous Unboundedness -/

/-- **Rank-two normal form of a nonconvex planar quadratic joint range**: when
`jointRange (quadFun A a p₀) (quadFun B b q₀)` fails to be convex for symmetric `A, B`, there
exist orthogonal nonzero directions `d, dPerp : ℝ × ℝ`, an offset `k : ℝ × ℝ`, a signature index
`p` with `p + 1 ≤ Fintype.card n`, scalars `t₁, t₂` with `t₂ ≠ 0`, and a surjective coordinate
map `coord : (n → ℝ) → (Fin p → ℝ) × ℝ` putting `(quadFun A a p₀ x, quadFun B b q₀ x)` into
rank-two normal form of signature `(p, 1)`. -/
theorem nonconvex_jointRange_normal_form {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (a b : n → ℝ) (p₀ q₀ : ℝ)
    (hnc : ¬ Convex ℝ (jointRange (quadFun A a p₀) (quadFun B b q₀))) :
    ∃ (d dPerp : ℝ × ℝ) (k : ℝ × ℝ) (p : ℕ) (t₁ t₂ : ℝ)
      (coord : (n → ℝ) → (Fin p → ℝ) × ℝ),
      d ≠ 0 ∧
      dPerp ≠ 0 ∧
      dPerp.1 * d.1 + dPerp.2 * d.2 = 0 ∧
      p + 1 ≤ Fintype.card n ∧
      t₂ ≠ 0 ∧
      Function.Surjective coord ∧
      (∀ y : (Fin p → ℝ) × ℝ,
        (∑ i : Fin p, (y.1 i) ^ 2) - y.2 ^ 2 = -1 →
          (if h : 0 < p then t₁ * y.1 ⟨0, h⟩ else 0) + t₂ * y.2 ≠ 0) ∧
      (∀ x : n → ℝ,
        (quadFun A a p₀ x, quadFun B b q₀ x) =
          ((∑ i : Fin p, ((coord x).1 i) ^ 2) - (coord x).2 ^ 2) • d +
            ((if h : 0 < p then t₁ * (coord x).1 ⟨0, h⟩ else 0) + t₂ * (coord x).2) • dPerp +
            k) := by
  classical
  rw [jointRange_convex_iff hA hB a b p₀ q₀] at hnc
  push Not at hnc
  obtain ⟨d, hd, hA1, hA2, hA3, hA4⟩ := hnc
  obtain ⟨Q, β, x_c, k, hQ, hhomog, hkerQ, hβ_iff, hform⟩ :=
    colinear_complete_square' hA hB p₀ q₀ hd hA2 hA1
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : Q = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hcoe : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = ev := by ext i; simp [ev]
    have hstar : star (hH.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rwa [hcoe, hstar] at hs
  have h_adj : ∀ (M : Matrix n n ℝ) (x y : n → ℝ), (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Mᵀ *ᵥ y := by
    intro M x y
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  have hquad_u : ∀ u : n → ℝ, (U *ᵥ u) ⬝ᵥ Q *ᵥ (U *ᵥ u) = ∑ i : n, ev i * (u i) ^ 2 := fun u ↦ by
    have hdiag : Uᵀ * Q * U = Matrix.diagonal ev := by
      calc Uᵀ * Q * U
          = Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U := by rw [hspec]
        _ = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ev := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    calc (U *ᵥ u) ⬝ᵥ Q *ᵥ (U *ᵥ u)
        = u ⬝ᵥ Uᵀ *ᵥ (Q *ᵥ (U *ᵥ u)) := h_adj U u (Q *ᵥ (U *ᵥ u))
      _ = u ⬝ᵥ (Uᵀ * Q * U) *ᵥ u := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ Matrix.diagonal ev *ᵥ u := by rw [hdiag]
      _ = ∑ i : n, ev i * (u i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  let β_u : n → ℝ := Uᵀ *ᵥ β
  have hβ_u_eq : ∀ u : n → ℝ, β ⬝ᵥ (U *ᵥ u) = β_u ⬝ᵥ u := fun u ↦ by
    calc β ⬝ᵥ (U *ᵥ u)
        = (U *ᵥ u) ⬝ᵥ β := dotProduct_comm _ _
      _ = u ⬝ᵥ Uᵀ *ᵥ β := h_adj U u β
      _ = β_u ⬝ᵥ u := dotProduct_comm _ _
  have hβ_u_zero : ∀ i : n, ev i = 0 → β_u i = 0 := fun i hevi ↦ by
    have hQv : Q *ᵥ (U *ᵥ Pi.single i 1) = 0 := by
      rw [hspec]
      calc (U * Matrix.diagonal ev * Uᵀ) *ᵥ (U *ᵥ Pi.single i 1)
          = U *ᵥ (Matrix.diagonal ev *ᵥ ((Uᵀ * U) *ᵥ Pi.single i 1)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (Matrix.diagonal ev *ᵥ Pi.single i 1) := by rw [hUtU, Matrix.one_mulVec]
        _ = 0 := by
            have hd0 : Matrix.diagonal ev *ᵥ Pi.single i (1 : ℝ) = 0 := by
              ext j; by_cases hij : j = i <;> simp [hij, hevi]
            rw [hd0, Matrix.mulVec_zero]
    have h0 := hkerQ _ hQv
    rw [hβ_u_eq] at h0
    simpa using h0
  let S_pos : Finset n := Finset.univ.filter fun i ↦ 0 < ev i
  let S_neg : Finset n := Finset.univ.filter fun i ↦ ev i < 0
  have hS_neg_le_one : S_neg.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
    have hev₁ : ev j₁ < 0 := (Finset.mem_filter.mp hj₁).2
    have hev₂ : ev j₂ < 0 := (Finset.mem_filter.mp hj₂).2
    let r₁ : ℝ := Real.sqrt (-ev j₁)
    let r₂ : ℝ := Real.sqrt (-ev j₂)
    have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (by linarith)
    have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (by linarith)
    let u_path : ℝ → (n → ℝ) := fun θ ↦
      (Real.cos θ / r₁) • Pi.single j₁ 1 + (Real.sin θ / r₂) • Pi.single j₂ 1
    have hu_quad : ∀ θ : ℝ, (U *ᵥ u_path θ) ⬝ᵥ Q *ᵥ (U *ᵥ u_path θ) = -1 := fun θ ↦ by
      rw [hquad_u]
      have hsub : ({j₁, j₂} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
        simp only [u_path, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_one, mul_zero,
          add_zero, zero_add]
        have hsq1 : r₁ ^ 2 = -ev j₁ := Real.sq_sqrt (by linarith)
        have hsq2 : r₂ ^ 2 = -ev j₂ := Real.sq_sqrt (by linarith)
        have h1 : ev j₁ * (Real.cos θ / r₁) ^ 2 = -(Real.cos θ ^ 2) := by
          rw [div_pow, hsq1]; field_simp [show ev j₁ ≠ 0 from hev₁.ne]
        have h2 : ev j₂ * (Real.sin θ / r₂) ^ 2 = -(Real.sin θ ^ 2) := by
          rw [div_pow, hsq2]; field_simp [show ev j₂ ≠ 0 from hev₂.ne]
        rw [h1, h2]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      · intro k _ hk_not
        have hk1 : k ≠ j₁ := fun h ↦ hk_not (by simp [h])
        have hk2 : k ≠ j₂ := fun h ↦ hk_not (by simp [h])
        simp [u_path, hk1, hk2]
    let φ : ℝ → ℝ := fun θ ↦ β_u ⬝ᵥ u_path θ
    have hφ_cont : ContinuousOn φ (Set.Icc 0 Real.pi) := by
      have hc : Continuous φ := by
        dsimp [φ, u_path, dotProduct]
        fun_prop
      exact hc.continuousOn
    have hφ_pi : φ Real.pi = -φ 0 := by
      dsimp [φ, u_path]
      simp [Real.cos_pi, Real.sin_pi]
      ring
    have hopp : (φ 0 ≤ 0 ∧ 0 ≤ φ Real.pi) ∨ (φ Real.pi ≤ 0 ∧ 0 ≤ φ 0) := by
      rcases le_or_gt 0 (φ 0) with h0 | h0
      · exact Or.inr ⟨by linarith, h0⟩
      · exact Or.inl ⟨h0.le, by linarith⟩
    obtain ⟨θ₀, _, hθ₀⟩ := exists_eq_on_Icc_of_continuous Real.pi_pos.le hφ_cont hopp
    have hβ_zero : β ⬝ᵥ (U *ᵥ u_path θ₀) = 0 := by
      rw [hβ_u_eq]; exact hθ₀
    refine hA4 (U *ᵥ u_path θ₀) ?_ ((hβ_iff _).mpr hβ_zero)
    rw [hhomog, hu_quad θ₀, neg_one_smul]
  have hS_neg_ne : S_neg.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨z₀, hz₀⟩ := hA3
    have hq0 : z₀ ⬝ᵥ Q *ᵥ z₀ = -1 := by
      have h1 : (z₀ ⬝ᵥ Q *ᵥ z₀) • d = (-1 : ℝ) • d := by
        rw [← hhomog z₀, hz₀, neg_one_smul]
      have h1' : (z₀ ⬝ᵥ Q *ᵥ z₀) • d + (0 : ℝ) • (-d.2, d.1) =
          (-1 : ℝ) • d + (0 : ℝ) • (-d.2, d.1) := by simpa using h1
      exact (orthog_basis_inj' hd h1').1
    have hUz : U *ᵥ (Uᵀ *ᵥ z₀) = z₀ := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hsum_nn : 0 ≤ ∑ i : n, ev i * ((Uᵀ *ᵥ z₀) i) ^ 2 := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hev_nn : 0 ≤ ev i := by
        by_contra! hlt
        have hm : i ∈ S_neg := by simp [S_neg, hlt]
        rw [hempty] at hm
        exact Finset.notMem_empty i hm
      exact mul_nonneg hev_nn (sq_nonneg _)
    have hq_eq : z₀ ⬝ᵥ Q *ᵥ z₀ = ∑ i : n, ev i * ((Uᵀ *ᵥ z₀) i) ^ 2 := by
      conv_lhs => rw [← hUz]
      exact hquad_u (Uᵀ *ᵥ z₀)
    linarith
  obtain ⟨i_neg, hi_neg_eq⟩ := Finset.card_eq_one.mp
    (le_antisymm hS_neg_le_one (Finset.one_le_card.mpr hS_neg_ne))
  have hi_neg_lt : ev i_neg < 0 := by
    have hm : i_neg ∈ S_neg := hi_neg_eq ▸ Finset.mem_singleton_self i_neg
    exact (Finset.mem_filter.mp hm).2
  let p : ℕ := S_pos.card
  have hp_card : p + 1 ≤ Fintype.card n := by
    have hdisj : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      linarith
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hi_neg_eq, Finset.card_singleton] at hsum_card
    have hle : (S_pos ∪ S_neg).card ≤ Fintype.card n := Finset.card_le_univ _
    rw [hi_neg_eq] at hle
    dsimp [p]
    linarith
  let e_pos : Fin p ≃ S_pos := (Finset.equivFin S_pos).symm
  let r_pos : Fin p → ℝ := fun k ↦ Real.sqrt (ev (e_pos k).1)
  have hr_pos_gt : ∀ k : Fin p, 0 < r_pos k := fun k ↦
    Real.sqrt_pos.mpr (Finset.mem_filter.mp (e_pos k).2).2
  let r_neg : ℝ := Real.sqrt (-ev i_neg)
  have hr_neg_gt : 0 < r_neg := Real.sqrt_pos.mpr (by linarith)
  let c_pos : Fin p → ℝ := fun k ↦ β_u (e_pos k).1 / r_pos k
  let t₂ : ℝ := β_u i_neg / r_neg
  have h_decomp_u : ∀ u : n → ℝ,
      let w : Fin p → ℝ := fun k ↦ r_pos k * u (e_pos k).1
      let y₂ : ℝ := r_neg * u i_neg
      (∑ i : n, ev i * (u i) ^ 2) = (∑ k : Fin p, (w k) ^ 2) - y₂ ^ 2 ∧
      β_u ⬝ᵥ u = (∑ k : Fin p, c_pos k * w k) + t₂ * y₂ := fun u ↦ by
    dsimp only
    have hpart : ∀ i : n, i ∈ S_pos ∨ i = i_neg ∨ ev i = 0 := fun i ↦ by
      rcases lt_trichotomy (ev i) 0 with hlt | heq | hgt
      · right; left
        have hm : i ∈ S_neg := by simp [S_neg, hlt]
        rw [hi_neg_eq, Finset.mem_singleton] at hm
        exact hm
      · right; right; exact heq
      · left; simp [S_pos, hgt]
    refine ⟨?_, ?_⟩
    · have hpos_sum : ∑ k : Fin p, (r_pos k * u (e_pos k).1) ^ 2 =
          ∑ i ∈ S_pos, ev i * (u i) ^ 2 := by
        conv_rhs =>
          rw [← Finset.sum_coe_sort S_pos (fun i ↦ ev i * (u i) ^ 2),
            ← Equiv.sum_comp e_pos (fun s : S_pos ↦ ev s.1 * (u s.1) ^ 2)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsq : r_pos k ^ 2 = ev (e_pos k).1 :=
          Real.sq_sqrt (Finset.mem_filter.mp (e_pos k).2).2.le
        calc (r_pos k * u (e_pos k).1) ^ 2 = r_pos k ^ 2 * (u (e_pos k).1) ^ 2 := by ring
          _ = ev (e_pos k).1 * (u (e_pos k).1) ^ 2 := by rw [hsq]
      rw [hpos_sum]
      have hneg_sq : (r_neg * u i_neg) ^ 2 = -ev i_neg * (u i_neg) ^ 2 := by
        have hsq : r_neg ^ 2 = -ev i_neg := Real.sq_sqrt (by linarith)
        calc (r_neg * u i_neg) ^ 2 = r_neg ^ 2 * (u i_neg) ^ 2 := by ring
          _ = -ev i_neg * (u i_neg) ^ 2 := by rw [hsq]
      rw [hneg_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_neg)]
      have herase_eq : ∑ i ∈ Finset.univ.erase i_neg, ev i * (u i) ^ 2 =
          ∑ i ∈ S_pos, ev i * (u i) ^ 2 := by
        refine (Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩)
          fun i _ hi_not ↦ ?_).symm
        · intro heq
          have hm : i_neg ∈ S_pos := heq ▸ hi
          linarith [(Finset.mem_filter.mp hm).2, hi_neg_lt]
        · rcases hpart i with hp_i | rfl | hz_i
          · exact (hi_not hp_i).elim
          · simp at *
          · simp [hz_i]
      rw [herase_eq]
      ring
    · have hpos_sum : ∑ k : Fin p, c_pos k * (r_pos k * u (e_pos k).1) =
          ∑ i ∈ S_pos, β_u i * u i := by
        conv_rhs =>
          rw [← Finset.sum_coe_sort S_pos (fun i ↦ β_u i * u i),
            ← Equiv.sum_comp e_pos (fun s : S_pos ↦ β_u s.1 * u s.1)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [c_pos]
        field_simp [(hr_pos_gt k).ne']
      rw [hpos_sum, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_neg)]
      have herase_eq : ∑ i ∈ Finset.univ.erase i_neg, β_u i * u i =
          ∑ i ∈ S_pos, β_u i * u i := by
        refine (Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩)
          fun i _ hi_not ↦ ?_).symm
        · intro heq
          have hm : i_neg ∈ S_pos := heq ▸ hi
          linarith [(Finset.mem_filter.mp hm).2, hi_neg_lt]
        · rcases hpart i with hp_i | rfl | hz_i
          · exact (hi_not hp_i).elim
          · simp at *
          · simp [hβ_u_zero i hz_i]
      rw [herase_eq]
      have hneg_term : t₂ * (r_neg * u i_neg) = β_u i_neg * u i_neg := by
        dsimp [t₂]; field_simp [hr_neg_gt.ne']
      rw [hneg_term]
      ring
  have ht₂_ne : t₂ ≠ 0 := by
    intro ht₂0
    let u₀ : n → ℝ := Pi.single i_neg (1 / r_neg)
    have hq₀ : (U *ᵥ u₀) ⬝ᵥ Q *ᵥ (U *ᵥ u₀) = -1 := by
      rw [hquad_u, (h_decomp_u u₀).1]
      have hw0 : ∀ k : Fin p, r_pos k * u₀ (e_pos k).1 = 0 := fun k ↦ by
        have hne_i : (e_pos k).1 ≠ i_neg := by
          intro h
          have hm := (Finset.mem_filter.mp (e_pos k).2).2
          rw [h] at hm
          linarith
        simp [u₀, hne_i]
      have hy0 : r_neg * u₀ i_neg = 1 := by
        simp only [u₀, Pi.single_apply, ↓reduceIte]
        exact mul_div_cancel₀ _ hr_neg_gt.ne'
      simp [hw0, hy0]
    have hβ₀ : β ⬝ᵥ (U *ᵥ u₀) = 0 := by
      rw [hβ_u_eq, (h_decomp_u u₀).2]
      have hw0 : ∀ k : Fin p, r_pos k * u₀ (e_pos k).1 = 0 := fun k ↦ by
        have hne_i : (e_pos k).1 ≠ i_neg := by
          intro h
          have hm := (Finset.mem_filter.mp (e_pos k).2).2
          rw [h] at hm
          linarith
        simp [u₀, hne_i]
      simp [hw0, ht₂0]
    refine hA4 (U *ᵥ u₀) ?_ ((hβ_iff _).mpr hβ₀)
    rw [hhomog, hq₀, neg_one_smul]
  have hrot : ∃ (t₁ : ℝ) (H : Matrix (Fin p) (Fin p) ℝ),
      H * H = 1 ∧
      ∀ w : Fin p → ℝ,
        (∑ k : Fin p, ((H *ᵥ w) k) ^ 2) = (∑ k : Fin p, (w k) ^ 2) ∧
        c_pos ⬝ᵥ w = (if h : 0 < p then t₁ * (H *ᵥ w) ⟨0, h⟩ else 0) := by
    by_cases hp0 : 0 < p
    · obtain ⟨t₁, H, hH_symm, hHH, hH_prop⟩ := householder_fin_exists hp0 c_pos
      refine ⟨t₁, H, hHH, fun w ↦ ?_⟩
      obtain ⟨hnorm, hdot⟩ := hH_prop (H *ᵥ w)
      have hHHw : H *ᵥ (H *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
      rw [hHHw] at hnorm hdot
      exact ⟨hnorm.symm, by simp [hp0, hdot]⟩
    · refine ⟨0, 1, Matrix.mul_one 1, fun w ↦ ?_⟩
      have hp_eq : p = 0 := Nat.eq_zero_of_not_pos hp0
      have hsum0 : ∑ k : Fin p, ((1 *ᵥ w) k) ^ 2 = ∑ k : Fin p, (w k) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by simp
      have hdot0 : c_pos ⬝ᵥ w = 0 :=
        Finset.sum_eq_zero fun k _ ↦ (by have := k.isLt; omega : False).elim
      exact ⟨hsum0, by simp [hp0, hdot0]⟩
  obtain ⟨t₁, H, hHH, hH_prop⟩ := hrot
  let dPerp : ℝ × ℝ := (-d.2, d.1)
  have hdPerp : dPerp ≠ 0 := by
    intro h0; apply hd; ext
    · exact congrArg Prod.snd h0
    · have hfst := congrArg Prod.fst h0; dsimp [dPerp] at hfst; exact neg_eq_zero.mp hfst
  have hd_orth : dPerp.1 * d.1 + dPerp.2 * d.2 = 0 := by dsimp [dPerp]; ring
  let coord : (n → ℝ) → (Fin p → ℝ) × ℝ := fun x ↦
    let u : n → ℝ := Uᵀ *ᵥ (x + x_c)
    (H *ᵥ (fun k : Fin p ↦ r_pos k * u (e_pos k).1), r_neg * u i_neg)
  have hcoord_surj : Function.Surjective coord := fun ⟨y₁, y₂⟩ ↦ by
    let w : Fin p → ℝ := H *ᵥ y₁
    let u : n → ℝ := fun i ↦
      if hi : i ∈ S_pos then w (e_pos.symm ⟨i, hi⟩) / r_pos (e_pos.symm ⟨i, hi⟩)
      else if i = i_neg then y₂ / r_neg
      else 0
    refine ⟨U *ᵥ u - x_c, ?_⟩
    have hu_eq : Uᵀ *ᵥ ((U *ᵥ u - x_c) + x_c) = u := by
      rw [sub_add_cancel, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have hw_eq : (fun k : Fin p ↦ r_pos k * u (e_pos k).1) = w := by
      ext k
      have hk_mem : (e_pos k).1 ∈ S_pos := (e_pos k).2
      simp only [u, hk_mem, ↓reduceDIte]
      rw [Equiv.symm_apply_apply]
      exact mul_div_cancel₀ _ (hr_pos_gt k).ne'
    have hy₂_eq : r_neg * u i_neg = y₂ := by
      have hi_not : i_neg ∉ S_pos := by
        simp [S_pos, hi_neg_lt.le]
      simp only [u, hi_not, ↓reduceDIte, ↓reduceIte]
      exact mul_div_cancel₀ _ hr_neg_gt.ne'
    ext k
    · change (H *ᵥ (fun j : Fin p ↦ r_pos j * (Uᵀ *ᵥ ((U *ᵥ u - x_c) + x_c)) (e_pos j).1)) k =
        y₁ k
      rw [hu_eq, hw_eq]
      dsimp [w]
      rw [Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
    · change r_neg * (Uᵀ *ᵥ ((U *ᵥ u - x_c) + x_c)) i_neg = y₂
      rw [hu_eq, hy₂_eq]
  refine ⟨d, dPerp, k, p, t₁, t₂, coord, hd, hdPerp, hd_orth, hp_card, ht₂_ne, hcoord_surj,
    fun y hy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hcoord_surj y
    let z : n → ℝ := x + x_c
    have hUz : U *ᵥ (Uᵀ *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    obtain ⟨hq_u, hβ_u⟩ := h_decomp_u (Uᵀ *ᵥ z)
    obtain ⟨hnorm_y, hdot_y⟩ := hH_prop (fun k : Fin p ↦ r_pos k * (Uᵀ *ᵥ z) (e_pos k).1)
    have hy1 : (coord x).1 = y.1 := congrArg Prod.fst hx
    have hy2 : (coord x).2 = y.2 := congrArg Prod.snd hx
    have hzq : z ⬝ᵥ Q *ᵥ z = -1 := by
      conv_lhs => rw [← hUz]
      rw [hquad_u, hq_u, ← hnorm_y]
      change (∑ i : Fin p, ((coord x).1 i) ^ 2) - (coord x).2 ^ 2 = -1
      rw [hy1, hy2]
      exact hy
    have hzβ : β ⬝ᵥ z = (if h : 0 < p then t₁ * y.1 ⟨0, h⟩ else 0) + t₂ * y.2 := by
      conv_lhs => rw [← hUz]
      rw [hβ_u_eq, hβ_u]
      change (c_pos ⬝ᵥ fun k ↦ r_pos k * (Uᵀ *ᵥ z) (e_pos k).1) + t₂ * (r_neg * (Uᵀ *ᵥ z) i_neg) = _
      rw [hdot_y]
      change (if h : 0 < p then t₁ * (coord x).1 ⟨0, h⟩ else 0) + t₂ * (coord x).2 = _
      rw [hy1, hy2]
    intro h0
    rw [← hzβ] at h0
    exact hA4 z (by rw [hhomog, hzq, neg_one_smul]) ((hβ_iff z).mpr h0)
  · let z : n → ℝ := x + x_c
    have hzx : z - x_c = x := add_sub_cancel_right x x_c
    have hUz : U *ᵥ (Uᵀ *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    obtain ⟨hq_u, hβ_u⟩ := h_decomp_u (Uᵀ *ᵥ z)
    obtain ⟨hnorm_y, hdot_y⟩ := hH_prop (fun k : Fin p ↦ r_pos k * (Uᵀ *ᵥ z) (e_pos k).1)
    have hzq : z ⬝ᵥ Q *ᵥ z = (∑ i : Fin p, ((coord x).1 i) ^ 2) - (coord x).2 ^ 2 := by
      conv_lhs => rw [← hUz]
      rw [hquad_u, hq_u, ← hnorm_y]
    have hzβ : β ⬝ᵥ z =
        (if h : 0 < p then t₁ * (coord x).1 ⟨0, h⟩ else 0) + t₂ * (coord x).2 := by
      conv_lhs => rw [← hUz]
      rw [hβ_u_eq, hβ_u]
      change (c_pos ⬝ᵥ fun k ↦ r_pos k * (Uᵀ *ᵥ z) (e_pos k).1) + t₂ * (r_neg * (Uᵀ *ᵥ z) i_neg) = _
      rw [hdot_y]
    have hf := hform z
    rw [hzx, hzq, hzβ] at hf
    exact hf

/-- **Simultaneous unboundedness below when `1 ≤ p`**: in the rank-two nonconvex normal form,
whenever `1 ≤ p`, both `quadFun A a p₀` and `quadFun B b q₀` can be made simultaneously smaller
than any given bounds `M₁, M₂ : ℝ`. -/
theorem exists_quadFun_lt_of_normal_form_pos {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {a b : n → ℝ} {p₀ q₀ : ℝ}
    {d dPerp k : ℝ × ℝ} {p : ℕ} (hp : 1 ≤ p) {t₁ t₂ : ℝ}
    {coord : (n → ℝ) → (Fin p → ℝ) × ℝ}
    (hd : d ≠ 0) (hdPerp : dPerp ≠ 0) (hd_orth : dPerp.1 * d.1 + dPerp.2 * d.2 = 0)
    (ht₂ : t₂ ≠ 0) (hsurj : Function.Surjective coord)
    (hform : ∀ x : n → ℝ,
      (quadFun A a p₀ x, quadFun B b q₀ x) =
        ((∑ i : Fin p, ((coord x).1 i) ^ 2) - (coord x).2 ^ 2) • d +
          ((if h : 0 < p then t₁ * (coord x).1 ⟨0, h⟩ else 0) + t₂ * (coord x).2) • dPerp +
          k)
    (M₁ M₂ : ℝ) :
    ∃ x : n → ℝ, quadFun A a p₀ x < M₁ ∧ quadFun B b q₀ x < M₂ := by
  have hp0 : 0 < p := hp
  let i₀ : Fin p := ⟨0, hp0⟩
  let e₀ : Fin p → ℝ := Pi.single i₀ 1
  have heval : ∀ (y₁ : Fin p → ℝ) (y₂ : ℝ),
      ∃ x : n → ℝ,
        quadFun A a p₀ x =
          ((∑ i : Fin p, (y₁ i) ^ 2) - y₂ ^ 2) * d.1 + (t₁ * y₁ i₀ + t₂ * y₂) * dPerp.1 + k.1 ∧
        quadFun B b q₀ x =
          ((∑ i : Fin p, (y₁ i) ^ 2) - y₂ ^ 2) * d.2 + (t₁ * y₁ i₀ + t₂ * y₂) * dPerp.2 + k.2 := by
    intro y₁ y₂
    obtain ⟨x, hx⟩ := hsurj (y₁, y₂)
    have hf := hform x
    rw [hx] at hf
    have hf1 := congrArg Prod.fst hf
    have hf2 := congrArg Prod.snd hf
    simp only [hp0, ↓reduceDIte, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf1
    simp only [hp0, ↓reduceDIte, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hf2
    exact ⟨x, hf1, hf2⟩
  have hsum_e0 : ∀ c : ℝ, ∑ i : Fin p, ((c • e₀) i) ^ 2 = c ^ 2 := fun c ↦ by
    rw [Finset.sum_eq_single i₀]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  by_cases hd1 : d.1 = 0
  · have hd2_ne : d.2 ≠ 0 := fun h2 ↦ hd (Prod.ext hd1 h2)
    have he2_eq : dPerp.2 = 0 := by
      have h0 : dPerp.2 * d.2 = 0 := by
        rw [hd1, mul_zero, zero_add] at hd_orth; exact hd_orth
      exact (mul_eq_zero.mp h0).resolve_right hd2_ne
    have he1_ne : dPerp.1 ≠ 0 := fun h1 ↦ hdPerp (Prod.ext h1 he2_eq)
    have hce1_ne : t₂ * dPerp.1 ≠ 0 := mul_ne_zero ht₂ he1_ne
    have hce1_pos : 0 < |t₂ * dPerp.1| := abs_pos.mpr hce1_ne
    rcases lt_or_gt_of_ne hd2_ne with hd2_lt | hd2_gt
    · let s : ℝ := max 1 (max ((|k.1| + |M₁| + 1) / |t₂ * dPerp.1|)
        (Real.sqrt ((|k.2| + |M₂| + 1) / (3 * (-d.2))) + 1))
      have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left _ _)
      let c₁ : ℝ := -2 * realSign (t₁ * dPerp.1) * s
      let y₂ : ℝ := -realSign (t₂ * dPerp.1) * s
      obtain ⟨x, hfx, hgx⟩ := heval (c₁ • e₀) y₂
      refine ⟨x, ?_, ?_⟩
      · rw [hfx, hd1, mul_zero, zero_add]
        have hlin : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.1 =
            -2 * |t₁ * dPerp.1| * s - |t₂ * dPerp.1| * s := by
          have hid : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.1 =
              2 * (-realSign (t₁ * dPerp.1) * (t₁ * dPerp.1)) * s +
                (-realSign (t₂ * dPerp.1) * (t₂ * dPerp.1)) * s := by
            simp only [c₁, y₂, e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]; ring
          rw [hid, neg_realSign_mul_eq_neg_abs, neg_realSign_mul_eq_neg_abs]; ring
        rw [hlin]
        have hdiv : (|k.1| + |M₁| + 1) / |t₂ * dPerp.1| ≤ s :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hs_b1 : |k.1| + |M₁| + 1 ≤ |t₂ * dPerp.1| * s := by
          linarith [(div_le_iff₀ hce1_pos).mp hdiv]
        have h1 : 0 ≤ |t₁ * dPerp.1| * s := mul_nonneg (abs_nonneg _) hs0
        linarith [le_abs_self k.1, neg_le_abs M₁]
      · rw [hgx, he2_eq, mul_zero, add_zero, hsum_e0]
        have hquad_val : (c₁ ^ 2 - y₂ ^ 2) * d.2 = -(3 * (-d.2) * s ^ 2) := by
          have hc1_sq : c₁ ^ 2 = 4 * s ^ 2 := by
            calc c₁ ^ 2 = 4 * (realSign (t₁ * dPerp.1) ^ 2) * s ^ 2 := by dsimp [c₁]; ring
              _ = 4 * s ^ 2 := by rw [realSign_sq]; ring
          have hy2_sq : y₂ ^ 2 = s ^ 2 := by
            calc y₂ ^ 2 = (realSign (t₂ * dPerp.1) ^ 2) * s ^ 2 := by dsimp [y₂]; ring
              _ = s ^ 2 := by rw [realSign_sq]; ring
          rw [hc1_sq, hy2_sq]; ring
        rw [hquad_val]
        have hs_b2 : Real.sqrt ((|k.2| + |M₂| + 1) / (3 * (-d.2))) ≤ s := by
          have h : Real.sqrt ((|k.2| + |M₂| + 1) / (3 * (-d.2))) + 1 ≤ s :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hsq_b2 : (|k.2| + |M₂| + 1) / (3 * (-d.2)) ≤ s ^ 2 := by
          have hnn : 0 ≤ (|k.2| + |M₂| + 1) / (3 * (-d.2)) :=
            div_nonneg (by positivity) (by linarith)
          rw [← Real.sqrt_sq hs0] at hs_b2
          exact (Real.sqrt_le_sqrt_iff (sq_nonneg s)).mp hs_b2
        have hmul_b2 : |k.2| + |M₂| + 1 ≤ 3 * (-d.2) * s ^ 2 := by
          linarith [(div_le_iff₀ (by linarith : 0 < 3 * (-d.2))).mp hsq_b2]
        linarith [le_abs_self k.2, neg_le_abs M₂]
    · let s : ℝ := max 1 (max ((|k.1| + |M₁| + 1) / |t₂ * dPerp.1|)
        (Real.sqrt ((|k.2| + |M₂| + 1) / d.2) + 1))
      have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left _ _)
      let y₂ : ℝ := -realSign (t₂ * dPerp.1) * s
      obtain ⟨x, hfx, hgx⟩ := heval 0 y₂
      refine ⟨x, ?_, ?_⟩
      · rw [hfx, hd1, mul_zero, zero_add]
        have hlin : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * y₂) * dPerp.1 = -|t₂ * dPerp.1| * s := by
          have hid : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * y₂) * dPerp.1 =
              (-realSign (t₂ * dPerp.1) * (t₂ * dPerp.1)) * s := by dsimp [y₂]; ring
          rw [hid, neg_realSign_mul_eq_neg_abs]
        rw [hlin]
        have hdiv1 : (|k.1| + |M₁| + 1) / |t₂ * dPerp.1| ≤ s :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hs_b1 : |k.1| + |M₁| + 1 ≤ |t₂ * dPerp.1| * s := by
          linarith [(div_le_iff₀ hce1_pos).mp hdiv1]
        linarith [le_abs_self k.1, neg_le_abs M₁]
      · rw [hgx, he2_eq, mul_zero, add_zero]
        have hsum0 : ∑ i : Fin p, ((0 : Fin p → ℝ) i) ^ 2 = 0 := by simp
        have hy2_sq : y₂ ^ 2 = s ^ 2 := by
          calc y₂ ^ 2 = (realSign (t₂ * dPerp.1) ^ 2) * s ^ 2 := by dsimp [y₂]; ring
            _ = s ^ 2 := by rw [realSign_sq]; ring
        rw [hsum0, hy2_sq]
        have hs_b2 : Real.sqrt ((|k.2| + |M₂| + 1) / d.2) ≤ s := by
          have h : Real.sqrt ((|k.2| + |M₂| + 1) / d.2) + 1 ≤ s :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hsq_b2 : (|k.2| + |M₂| + 1) / d.2 ≤ s ^ 2 := by
          rw [← Real.sqrt_sq hs0] at hs_b2
          exact (Real.sqrt_le_sqrt_iff (sq_nonneg s)).mp hs_b2
        have hmul_b2 : |k.2| + |M₂| + 1 ≤ d.2 * s ^ 2 := by
          linarith [(div_le_iff₀ hd2_gt).mp hsq_b2]
        linarith [le_abs_self k.2, neg_le_abs M₂]
  · by_cases hd2 : d.2 = 0
    · have he1_eq : dPerp.1 = 0 := by
        have h0 : dPerp.1 * d.1 = 0 := by
          rw [hd2, mul_zero, add_zero] at hd_orth; exact hd_orth
        exact (mul_eq_zero.mp h0).resolve_right hd1
      have he2_ne : dPerp.2 ≠ 0 := fun h2 ↦ hdPerp (Prod.ext he1_eq h2)
      have hce2_ne : t₂ * dPerp.2 ≠ 0 := mul_ne_zero ht₂ he2_ne
      have hce2_pos : 0 < |t₂ * dPerp.2| := abs_pos.mpr hce2_ne
      rcases lt_or_gt_of_ne hd1 with hd1_lt | hd1_gt
      · let s : ℝ := max 1 (max ((|k.2| + |M₂| + 1) / |t₂ * dPerp.2|)
          (Real.sqrt ((|k.1| + |M₁| + 1) / (3 * (-d.1))) + 1))
        have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left _ _)
        let c₁ : ℝ := -2 * realSign (t₁ * dPerp.2) * s
        let y₂ : ℝ := -realSign (t₂ * dPerp.2) * s
        obtain ⟨x, hfx, hgx⟩ := heval (c₁ • e₀) y₂
        refine ⟨x, ?_, ?_⟩
        · rw [hfx, he1_eq, mul_zero, add_zero, hsum_e0]
          have hquad_val : (c₁ ^ 2 - y₂ ^ 2) * d.1 = -(3 * (-d.1) * s ^ 2) := by
            have hc1_sq : c₁ ^ 2 = 4 * s ^ 2 := by
              calc c₁ ^ 2 = 4 * (realSign (t₁ * dPerp.2) ^ 2) * s ^ 2 := by dsimp [c₁]; ring
                _ = 4 * s ^ 2 := by rw [realSign_sq]; ring
            have hy2_sq : y₂ ^ 2 = s ^ 2 := by
              calc y₂ ^ 2 = (realSign (t₂ * dPerp.2) ^ 2) * s ^ 2 := by dsimp [y₂]; ring
                _ = s ^ 2 := by rw [realSign_sq]; ring
            rw [hc1_sq, hy2_sq]; ring
          rw [hquad_val]
          have hs_b1 : Real.sqrt ((|k.1| + |M₁| + 1) / (3 * (-d.1))) ≤ s := by
            have h : Real.sqrt ((|k.1| + |M₁| + 1) / (3 * (-d.1))) + 1 ≤ s :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            linarith
          have hsq_b1 : (|k.1| + |M₁| + 1) / (3 * (-d.1)) ≤ s ^ 2 := by
            rw [← Real.sqrt_sq hs0] at hs_b1
            exact (Real.sqrt_le_sqrt_iff (sq_nonneg s)).mp hs_b1
          have hmul_b1 : |k.1| + |M₁| + 1 ≤ 3 * (-d.1) * s ^ 2 := by
            linarith [(div_le_iff₀ (by linarith : 0 < 3 * (-d.1))).mp hsq_b1]
          linarith [le_abs_self k.1, neg_le_abs M₁]
        · rw [hgx, hd2, mul_zero, zero_add]
          have hlin : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.2 =
              -2 * |t₁ * dPerp.2| * s - |t₂ * dPerp.2| * s := by
            have hid : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.2 =
                2 * (-realSign (t₁ * dPerp.2) * (t₁ * dPerp.2)) * s +
                  (-realSign (t₂ * dPerp.2) * (t₂ * dPerp.2)) * s := by
              simp only [c₁, y₂, e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]; ring
            rw [hid, neg_realSign_mul_eq_neg_abs, neg_realSign_mul_eq_neg_abs]; ring
          rw [hlin]
          have hdiv2 : (|k.2| + |M₂| + 1) / |t₂ * dPerp.2| ≤ s :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hs_b2 : |k.2| + |M₂| + 1 ≤ |t₂ * dPerp.2| * s := by
            linarith [(div_le_iff₀ hce2_pos).mp hdiv2]
          have h1 : 0 ≤ |t₁ * dPerp.2| * s := mul_nonneg (abs_nonneg _) hs0
          linarith [le_abs_self k.2, neg_le_abs M₂]
      · let s : ℝ := max 1 (max ((|k.2| + |M₂| + 1) / |t₂ * dPerp.2|)
          (Real.sqrt ((|k.1| + |M₁| + 1) / d.1) + 1))
        have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left _ _)
        let y₂ : ℝ := -realSign (t₂ * dPerp.2) * s
        obtain ⟨x, hfx, hgx⟩ := heval 0 y₂
        refine ⟨x, ?_, ?_⟩
        · rw [hfx, he1_eq, mul_zero, add_zero]
          have hsum0 : ∑ i : Fin p, ((0 : Fin p → ℝ) i) ^ 2 = 0 := by simp
          have hy2_sq : y₂ ^ 2 = s ^ 2 := by
            calc y₂ ^ 2 = (realSign (t₂ * dPerp.2) ^ 2) * s ^ 2 := by dsimp [y₂]; ring
              _ = s ^ 2 := by rw [realSign_sq]; ring
          rw [hsum0, hy2_sq]
          have hs_b1 : Real.sqrt ((|k.1| + |M₁| + 1) / d.1) ≤ s := by
            have h : Real.sqrt ((|k.1| + |M₁| + 1) / d.1) + 1 ≤ s :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            linarith
          have hsq_b1 : (|k.1| + |M₁| + 1) / d.1 ≤ s ^ 2 := by
            rw [← Real.sqrt_sq hs0] at hs_b1
            exact (Real.sqrt_le_sqrt_iff (sq_nonneg s)).mp hs_b1
          have hmul_b1 : |k.1| + |M₁| + 1 ≤ d.1 * s ^ 2 := by
            linarith [(div_le_iff₀ hd1_gt).mp hsq_b1]
          linarith [le_abs_self k.1, neg_le_abs M₁]
        · rw [hgx, hd2, mul_zero, zero_add]
          have hlin : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * y₂) * dPerp.2 = -|t₂ * dPerp.2| * s := by
            have hid : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * y₂) * dPerp.2 =
                (-realSign (t₂ * dPerp.2) * (t₂ * dPerp.2)) * s := by dsimp [y₂]; ring
            rw [hid, neg_realSign_mul_eq_neg_abs]
          rw [hlin]
          have hdiv2 : (|k.2| + |M₂| + 1) / |t₂ * dPerp.2| ≤ s :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hs_b2 : |k.2| + |M₂| + 1 ≤ |t₂ * dPerp.2| * s := by
            linarith [(div_le_iff₀ hce2_pos).mp hdiv2]
          linarith [le_abs_self k.2, neg_le_abs M₂]
    · rcases lt_or_gt_of_ne hd1 with hd1_lt | hd1_gt <;>
        rcases lt_or_gt_of_ne hd2 with hd2_lt | hd2_gt
      · let B₁ : ℝ := (|t₁ * dPerp.1| + |k.1| + |M₁| + 1) / (-d.1)
        let B₂ : ℝ := (|t₁ * dPerp.2| + |k.2| + |M₂| + 1) / (-d.2)
        let s : ℝ := max 1 (max B₁ B₂)
        have hs1 : 1 ≤ s := le_max_left _ _
        have hs0 : 0 ≤ s := by linarith
        obtain ⟨x, hfx, hgx⟩ := heval (s • e₀) 0
        refine ⟨x, ?_, ?_⟩
        · rw [hfx, hsum_e0]
          have hq_eq : (s ^ 2 - (0 : ℝ) ^ 2) * d.1 = -((-d.1) * s ^ 2) := by ring
          rw [hq_eq]
          have hdiv1 : B₁ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
          dsimp [B₁] at hdiv1
          have hs_b1 : |t₁ * dPerp.1| + |k.1| + |M₁| + 1 ≤ (-d.1) * s := by
            linarith [(div_le_iff₀ (by linarith : 0 < -d.1)).mp hdiv1]
          have hs_b1_sq : (|t₁ * dPerp.1| + |k.1| + |M₁| + 1) * s ≤ (-d.1) * s ^ 2 := by
            nlinarith
          have hkM1 : |k.1| + |M₁| + 1 ≤ (|k.1| + |M₁| + 1) * s :=
            le_mul_of_one_le_right (by positivity) hs1
          have hlin : (t₁ * (s • e₀) i₀ + t₂ * 0) * dPerp.1 ≤ |t₁ * dPerp.1| * s := by
            have hid : (t₁ * (s • e₀) i₀ + t₂ * 0) * dPerp.1 = (t₁ * dPerp.1) * s := by
              simp [e₀]; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hs0
          linarith [le_abs_self k.1, neg_le_abs M₁]
        · rw [hgx, hsum_e0]
          have hq_eq : (s ^ 2 - (0 : ℝ) ^ 2) * d.2 = -((-d.2) * s ^ 2) := by ring
          rw [hq_eq]
          have hdiv2 : B₂ ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
          dsimp [B₂] at hdiv2
          have hs_b2 : |t₁ * dPerp.2| + |k.2| + |M₂| + 1 ≤ (-d.2) * s := by
            linarith [(div_le_iff₀ (by linarith : 0 < -d.2)).mp hdiv2]
          have hs_b2_sq : (|t₁ * dPerp.2| + |k.2| + |M₂| + 1) * s ≤ (-d.2) * s ^ 2 := by
            nlinarith
          have hkM2 : |k.2| + |M₂| + 1 ≤ (|k.2| + |M₂| + 1) * s :=
            le_mul_of_one_le_right (by positivity) hs1
          have hlin : (t₁ * (s • e₀) i₀ + t₂ * 0) * dPerp.2 ≤ |t₁ * dPerp.2| * s := by
            have hid : (t₁ * (s • e₀) i₀ + t₂ * 0) * dPerp.2 = (t₁ * dPerp.2) * s := by
              simp [e₀]; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hs0
          linarith [le_abs_self k.2, neg_le_abs M₂]
      · have he_prod_pos : 0 < dPerp.1 * dPerp.2 := by
          have h1 : dPerp.1 * (-d.1) = dPerp.2 * d.2 := by linarith
          have hne : dPerp.2 * d.2 ≠ 0 := fun h0 ↦ by
            have he2 : dPerp.2 = 0 := (mul_eq_zero.mp h0).resolve_right hd2_gt.ne'
            have he1 : dPerp.1 = 0 := by
              have h0' : dPerp.1 * (-d.1) = 0 := by rw [h1, h0]
              exact (mul_eq_zero.mp h0').resolve_right (by linarith)
            exact hdPerp (Prod.ext he1 he2)
          have hsq_pos : 0 < (dPerp.1 * dPerp.2) * ((-d.1) * d.2) := by
            have hid : (dPerp.1 * dPerp.2) * ((-d.1) * d.2) = (dPerp.2 * d.2) ^ 2 := by
              calc (dPerp.1 * dPerp.2) * ((-d.1) * d.2)
                  = (dPerp.1 * (-d.1)) * (dPerp.2 * d.2) := by ring
                _ = (dPerp.2 * d.2) ^ 2 := by rw [h1]; ring
            rw [hid]
            exact sq_pos_of_ne_zero hne
          exact pos_of_mul_pos_left hsq_pos (mul_nonneg (by linarith) hd2_gt.le)
        have he1_ne : dPerp.1 ≠ 0 := left_ne_zero_of_mul he_prod_pos.ne'
        have he2_ne : dPerp.2 ≠ 0 := right_ne_zero_of_mul he_prod_pos.ne'
        have hce1_pos : 0 < |t₂ * dPerp.1| := abs_pos.mpr (mul_ne_zero ht₂ he1_ne)
        have hce2_pos : 0 < |t₂ * dPerp.2| := abs_pos.mpr (mul_ne_zero ht₂ he2_ne)
        let s : ℝ := max 1 (max ((|d.1| + |k.1| + |M₁| + 1) / |t₂ * dPerp.1|)
          ((|d.2| + |k.2| + |M₂| + 1) / |t₂ * dPerp.2|))
        have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left _ _)
        let c₁ : ℝ := -realSign (t₁ * dPerp.1) * s
        let y₂ : ℝ := -realSign (t₂ * dPerp.2) * Real.sqrt (1 + s ^ 2)
        obtain ⟨x, hfx, hgx⟩ := heval (c₁ • e₀) y₂
        have hquad_neg1 : (∑ i : Fin p, ((c₁ • e₀) i) ^ 2) - y₂ ^ 2 = -1 := by
          rw [hsum_e0]
          have hc1_sq : c₁ ^ 2 = s ^ 2 := by
            calc c₁ ^ 2 = (realSign (t₁ * dPerp.1) ^ 2) * s ^ 2 := by dsimp [c₁]; ring
              _ = s ^ 2 := by rw [realSign_sq]; ring
          have hy2_sq : y₂ ^ 2 = 1 + s ^ 2 := by
            calc y₂ ^ 2 = (realSign (t₂ * dPerp.2) ^ 2) * (Real.sqrt (1 + s ^ 2) ^ 2) := by
                  dsimp [y₂]; ring
              _ = 1 + s ^ 2 := by rw [realSign_sq, Real.sq_sqrt (by positivity)]; ring
          rw [hc1_sq, hy2_sq]; ring
        have hs_le_sqrt : s ≤ Real.sqrt (1 + s ^ 2) := by
          calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0).symm
            _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hsign_eq : realSign (t₂ * dPerp.2) = realSign (t₂ * dPerp.1) := by
          have hpos : 0 < t₂ ^ 2 * (dPerp.1 * dPerp.2) :=
            mul_pos (sq_pos_of_ne_zero ht₂) he_prod_pos
          rw [realSign_def, realSign_def]
          split_ifs with h1 h2 h3
          · rfl
          · exfalso; push Not at h2; nlinarith [show (t₂ * dPerp.2) * (t₂ * dPerp.1) =
              t₂ ^ 2 * (dPerp.1 * dPerp.2) by ring]
          · exfalso; push Not at h1; nlinarith [show (t₂ * dPerp.2) * (t₂ * dPerp.1) =
              t₂ ^ 2 * (dPerp.1 * dPerp.2) by ring]
          · rfl
        have hlin_bound : ∀ (t_a d_a : ℝ),
            (-realSign (t_a * d_a) * s) * (t_a * d_a) +
              (-realSign (t₂ * d_a) * Real.sqrt (1 + s ^ 2)) * (t₂ * d_a) ≤ -|t₂ * d_a| * s := by
          intro t_a d_a
          have hid : (-realSign (t_a * d_a) * s) * (t_a * d_a) +
              (-realSign (t₂ * d_a) * Real.sqrt (1 + s ^ 2)) * (t₂ * d_a) =
              (-realSign (t_a * d_a) * (t_a * d_a)) * s +
                (-realSign (t₂ * d_a) * (t₂ * d_a)) * Real.sqrt (1 + s ^ 2) := by ring
          rw [hid, neg_realSign_mul_eq_neg_abs, neg_realSign_mul_eq_neg_abs]
          have h1 : 0 ≤ |t_a * d_a| * s := mul_nonneg (abs_nonneg _) hs0
          have h2 : |t₂ * d_a| * s ≤ |t₂ * d_a| * Real.sqrt (1 + s ^ 2) :=
            mul_le_mul_of_nonneg_left hs_le_sqrt (abs_nonneg _)
          linarith
        refine ⟨x, ?_, ?_⟩
        · rw [hfx, hquad_neg1]
          have hlin1 : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.1 ≤ -|t₂ * dPerp.1| * s := by
            have hid : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.1 =
                (-realSign (t₁ * dPerp.1) * s) * (t₁ * dPerp.1) +
                  (-realSign (t₂ * dPerp.1) * Real.sqrt (1 + s ^ 2)) * (t₂ * dPerp.1) := by
              simp only [c₁, y₂, hsign_eq, e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
              ring
            rw [hid]
            exact hlin_bound t₁ dPerp.1
          have hdiv1 : (|d.1| + |k.1| + |M₁| + 1) / |t₂ * dPerp.1| ≤ s :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hs_b1 : |d.1| + |k.1| + |M₁| + 1 ≤ |t₂ * dPerp.1| * s := by
            linarith [(div_le_iff₀ hce1_pos).mp hdiv1]
          linarith [neg_le_abs d.1, le_abs_self k.1, neg_le_abs M₁]
        · rw [hgx, hquad_neg1]
          have hlin2 : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.2 ≤ -|t₂ * dPerp.2| * s := by
            have hid : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.2 =
                (-realSign (t₁ * dPerp.2) * s) * (t₁ * dPerp.2) +
                  (-realSign (t₂ * dPerp.2) * Real.sqrt (1 + s ^ 2)) * (t₂ * dPerp.2) := by
              have hsign1 : realSign (t₁ * dPerp.1) = realSign (t₁ * dPerp.2) := by
                by_cases ht10 : t₁ = 0
                · simp [ht10]
                · have hpos : 0 < t₁ ^ 2 * (dPerp.1 * dPerp.2) :=
                    mul_pos (sq_pos_of_ne_zero ht10) he_prod_pos
                  rw [realSign_def, realSign_def]
                  split_ifs with h1 h2 h3
                  · rfl
                  · exfalso; push Not at h2; nlinarith [show (t₁ * dPerp.1) * (t₁ * dPerp.2) =
                      t₁ ^ 2 * (dPerp.1 * dPerp.2) by ring]
                  · exfalso; push Not at h1; nlinarith [show (t₁ * dPerp.1) * (t₁ * dPerp.2) =
                      t₁ ^ 2 * (dPerp.1 * dPerp.2) by ring]
                  · rfl
              simp only [c₁, y₂, hsign1, e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
              ring
            rw [hid]
            exact hlin_bound t₁ dPerp.2
          have hdiv2 : (|d.2| + |k.2| + |M₂| + 1) / |t₂ * dPerp.2| ≤ s :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hs_b2 : |d.2| + |k.2| + |M₂| + 1 ≤ |t₂ * dPerp.2| * s := by
            linarith [(div_le_iff₀ hce2_pos).mp hdiv2]
          linarith [neg_le_abs d.2, le_abs_self k.2, neg_le_abs M₂]
      · have he_prod_pos : 0 < dPerp.1 * dPerp.2 := by
          have h1 : dPerp.2 * (-d.2) = dPerp.1 * d.1 := by linarith
          have hne : dPerp.1 * d.1 ≠ 0 := fun h0 ↦ by
            have he1 : dPerp.1 = 0 := (mul_eq_zero.mp h0).resolve_right hd1_gt.ne'
            have he2 : dPerp.2 = 0 := by
              have h0' : dPerp.2 * (-d.2) = 0 := by rw [h1, h0]
              exact (mul_eq_zero.mp h0').resolve_right (by linarith)
            exact hdPerp (Prod.ext he1 he2)
          have hsq_pos : 0 < (dPerp.1 * dPerp.2) * (d.1 * (-d.2)) := by
            have hid : (dPerp.1 * dPerp.2) * (d.1 * (-d.2)) = (dPerp.1 * d.1) ^ 2 := by
              calc (dPerp.1 * dPerp.2) * (d.1 * (-d.2))
                  = (dPerp.1 * d.1) * (dPerp.2 * (-d.2)) := by ring
                _ = (dPerp.1 * d.1) ^ 2 := by rw [h1]; ring
            rw [hid]
            exact sq_pos_of_ne_zero hne
          exact pos_of_mul_pos_left hsq_pos (mul_nonneg hd1_gt.le (by linarith))
        have he1_ne : dPerp.1 ≠ 0 := left_ne_zero_of_mul he_prod_pos.ne'
        have he2_ne : dPerp.2 ≠ 0 := right_ne_zero_of_mul he_prod_pos.ne'
        have hce1_pos : 0 < |t₂ * dPerp.1| := abs_pos.mpr (mul_ne_zero ht₂ he1_ne)
        have hce2_pos : 0 < |t₂ * dPerp.2| := abs_pos.mpr (mul_ne_zero ht₂ he2_ne)
        let s : ℝ := max 1 (max ((|d.1| + |k.1| + |M₁| + 1) / |t₂ * dPerp.1|)
          ((|d.2| + |k.2| + |M₂| + 1) / |t₂ * dPerp.2|))
        have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_left _ _)
        let c₁ : ℝ := -realSign (t₁ * dPerp.1) * s
        let y₂ : ℝ := -realSign (t₂ * dPerp.2) * Real.sqrt (1 + s ^ 2)
        obtain ⟨x, hfx, hgx⟩ := heval (c₁ • e₀) y₂
        have hquad_neg1 : (∑ i : Fin p, ((c₁ • e₀) i) ^ 2) - y₂ ^ 2 = -1 := by
          rw [hsum_e0]
          have hc1_sq : c₁ ^ 2 = s ^ 2 := by
            calc c₁ ^ 2 = (realSign (t₁ * dPerp.1) ^ 2) * s ^ 2 := by dsimp [c₁]; ring
              _ = s ^ 2 := by rw [realSign_sq]; ring
          have hy2_sq : y₂ ^ 2 = 1 + s ^ 2 := by
            calc y₂ ^ 2 = (realSign (t₂ * dPerp.2) ^ 2) * (Real.sqrt (1 + s ^ 2) ^ 2) := by
                  dsimp [y₂]; ring
              _ = 1 + s ^ 2 := by rw [realSign_sq, Real.sq_sqrt (by positivity)]; ring
          rw [hc1_sq, hy2_sq]; ring
        have hs_le_sqrt : s ≤ Real.sqrt (1 + s ^ 2) := by
          calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0).symm
            _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hsign_eq : realSign (t₂ * dPerp.2) = realSign (t₂ * dPerp.1) := by
          have hpos : 0 < t₂ ^ 2 * (dPerp.1 * dPerp.2) :=
            mul_pos (sq_pos_of_ne_zero ht₂) he_prod_pos
          rw [realSign_def, realSign_def]
          split_ifs with h1 h2 h3
          · rfl
          · exfalso; push Not at h2; nlinarith [show (t₂ * dPerp.2) * (t₂ * dPerp.1) =
              t₂ ^ 2 * (dPerp.1 * dPerp.2) by ring]
          · exfalso; push Not at h1; nlinarith [show (t₂ * dPerp.2) * (t₂ * dPerp.1) =
              t₂ ^ 2 * (dPerp.1 * dPerp.2) by ring]
          · rfl
        have hlin_bound : ∀ (t_a d_a : ℝ),
            (-realSign (t_a * d_a) * s) * (t_a * d_a) +
              (-realSign (t₂ * d_a) * Real.sqrt (1 + s ^ 2)) * (t₂ * d_a) ≤ -|t₂ * d_a| * s := by
          intro t_a d_a
          have hid : (-realSign (t_a * d_a) * s) * (t_a * d_a) +
              (-realSign (t₂ * d_a) * Real.sqrt (1 + s ^ 2)) * (t₂ * d_a) =
              (-realSign (t_a * d_a) * (t_a * d_a)) * s +
                (-realSign (t₂ * d_a) * (t₂ * d_a)) * Real.sqrt (1 + s ^ 2) := by ring
          rw [hid, neg_realSign_mul_eq_neg_abs, neg_realSign_mul_eq_neg_abs]
          have h1 : 0 ≤ |t_a * d_a| * s := mul_nonneg (abs_nonneg _) hs0
          have h2 : |t₂ * d_a| * s ≤ |t₂ * d_a| * Real.sqrt (1 + s ^ 2) :=
            mul_le_mul_of_nonneg_left hs_le_sqrt (abs_nonneg _)
          linarith
        refine ⟨x, ?_, ?_⟩
        · rw [hfx, hquad_neg1]
          have hlin1 : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.1 ≤ -|t₂ * dPerp.1| * s := by
            have hid : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.1 =
                (-realSign (t₁ * dPerp.1) * s) * (t₁ * dPerp.1) +
                  (-realSign (t₂ * dPerp.1) * Real.sqrt (1 + s ^ 2)) * (t₂ * dPerp.1) := by
              simp only [c₁, y₂, hsign_eq, e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
              ring
            rw [hid]
            exact hlin_bound t₁ dPerp.1
          have hdiv1 : (|d.1| + |k.1| + |M₁| + 1) / |t₂ * dPerp.1| ≤ s :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hs_b1 : |d.1| + |k.1| + |M₁| + 1 ≤ |t₂ * dPerp.1| * s := by
            linarith [(div_le_iff₀ hce1_pos).mp hdiv1]
          linarith [neg_le_abs d.1, le_abs_self k.1, neg_le_abs M₁]
        · rw [hgx, hquad_neg1]
          have hlin2 : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.2 ≤ -|t₂ * dPerp.2| * s := by
            have hid : (t₁ * (c₁ • e₀) i₀ + t₂ * y₂) * dPerp.2 =
                (-realSign (t₁ * dPerp.2) * s) * (t₁ * dPerp.2) +
                  (-realSign (t₂ * dPerp.2) * Real.sqrt (1 + s ^ 2)) * (t₂ * dPerp.2) := by
              have hsign1 : realSign (t₁ * dPerp.1) = realSign (t₁ * dPerp.2) := by
                by_cases ht10 : t₁ = 0
                · simp [ht10]
                · have hpos : 0 < t₁ ^ 2 * (dPerp.1 * dPerp.2) :=
                    mul_pos (sq_pos_of_ne_zero ht10) he_prod_pos
                  rw [realSign_def, realSign_def]
                  split_ifs with h1 h2 h3
                  · rfl
                  · exfalso; push Not at h2; nlinarith [show (t₁ * dPerp.1) * (t₁ * dPerp.2) =
                      t₁ ^ 2 * (dPerp.1 * dPerp.2) by ring]
                  · exfalso; push Not at h1; nlinarith [show (t₁ * dPerp.1) * (t₁ * dPerp.2) =
                      t₁ ^ 2 * (dPerp.1 * dPerp.2) by ring]
                  · rfl
              simp only [c₁, y₂, hsign1, e₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
              ring
            rw [hid]
            exact hlin_bound t₁ dPerp.2
          have hdiv2 : (|d.2| + |k.2| + |M₂| + 1) / |t₂ * dPerp.2| ≤ s :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hs_b2 : |d.2| + |k.2| + |M₂| + 1 ≤ |t₂ * dPerp.2| * s := by
            linarith [(div_le_iff₀ hce2_pos).mp hdiv2]
          linarith [neg_le_abs d.2, le_abs_self k.2, neg_le_abs M₂]
      · let B₁ : ℝ := (|t₂ * dPerp.1| + |k.1| + |M₁| + 1) / d.1
        let B₂ : ℝ := (|t₂ * dPerp.2| + |k.2| + |M₂| + 1) / d.2
        let s : ℝ := max 1 (max B₁ B₂)
        have hs1 : 1 ≤ s := le_max_left _ _
        have hs0 : 0 ≤ s := by linarith
        obtain ⟨x, hfx, hgx⟩ := heval 0 s
        have hsum0 : ∑ i : Fin p, ((0 : Fin p → ℝ) i) ^ 2 = 0 := by simp
        refine ⟨x, ?_, ?_⟩
        · rw [hfx, hsum0]
          have hq_eq : (0 - s ^ 2) * d.1 = -(d.1 * s ^ 2) := by ring
          rw [hq_eq]
          have hdiv1 : B₁ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
          dsimp [B₁] at hdiv1
          have hs_b1 : |t₂ * dPerp.1| + |k.1| + |M₁| + 1 ≤ d.1 * s := by
            linarith [(div_le_iff₀ hd1_gt).mp hdiv1]
          have hs_b1_sq : (|t₂ * dPerp.1| + |k.1| + |M₁| + 1) * s ≤ d.1 * s ^ 2 := by
            nlinarith
          have hkM1 : |k.1| + |M₁| + 1 ≤ (|k.1| + |M₁| + 1) * s :=
            le_mul_of_one_le_right (by positivity) hs1
          have hlin : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * s) * dPerp.1 ≤ |t₂ * dPerp.1| * s := by
            have hid : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * s) * dPerp.1 = (t₂ * dPerp.1) * s := by
              simp; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hs0
          linarith [le_abs_self k.1, neg_le_abs M₁]
        · rw [hgx, hsum0]
          have hq_eq : (0 - s ^ 2) * d.2 = -(d.2 * s ^ 2) := by ring
          rw [hq_eq]
          have hdiv2 : B₂ ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
          dsimp [B₂] at hdiv2
          have hs_b2 : |t₂ * dPerp.2| + |k.2| + |M₂| + 1 ≤ d.2 * s := by
            linarith [(div_le_iff₀ hd2_gt).mp hdiv2]
          have hs_b2_sq : (|t₂ * dPerp.2| + |k.2| + |M₂| + 1) * s ≤ d.2 * s ^ 2 := by
            nlinarith
          have hkM2 : |k.2| + |M₂| + 1 ≤ (|k.2| + |M₂| + 1) * s :=
            le_mul_of_one_le_right (by positivity) hs1
          have hlin : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * s) * dPerp.2 ≤ |t₂ * dPerp.2| * s := by
            have hid : (t₁ * (0 : Fin p → ℝ) i₀ + t₂ * s) * dPerp.2 = (t₂ * dPerp.2) * s := by
              simp; ring
            rw [hid]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hs0
          linarith [le_abs_self k.2, neg_le_abs M₂]

/-- **Nonconvex joint-range dichotomy**: whenever `jointRange (quadFun A a p₀) (quadFun B b q₀)`
is not convex for symmetric `A, B : Matrix n n ℝ`, either (`p = 0`) the pair `(quadFun A a p₀,
quadFun B b q₀)` is parameterized by a single real variable `y : ℝ` in parabolic normal form, or
(`p ≥ 1`) both quadratic functions are simultaneously unbounded below. -/
theorem not_convex_jointRange_dichotomy {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (a b : n → ℝ) (p₀ q₀ : ℝ)
    (hnc : ¬ Convex ℝ (jointRange (quadFun A a p₀) (quadFun B b q₀))) :
    (∃ (d₁ d₂ e₁ e₂ k₁ k₂ : ℝ),
      (d₁ ≠ 0 ∨ d₂ ≠ 0) ∧
      (e₁ ≠ 0 ∨ e₂ ≠ 0) ∧
      (∀ y : ℝ, ∃ x : n → ℝ,
        quadFun A a p₀ x = -d₁ * y ^ 2 + e₁ * y + k₁ ∧
        quadFun B b q₀ x = -d₂ * y ^ 2 + e₂ * y + k₂) ∧
      (∀ x : n → ℝ, ∃ y : ℝ,
        quadFun A a p₀ x = -d₁ * y ^ 2 + e₁ * y + k₁ ∧
        quadFun B b q₀ x = -d₂ * y ^ 2 + e₂ * y + k₂)) ∨
    (∀ M₁ M₂ : ℝ, ∃ x : n → ℝ, quadFun A a p₀ x < M₁ ∧ quadFun B b q₀ x < M₂) := by
  obtain ⟨d, dPerp, k, p, t₁, t₂, coord, hd, hdPerp, hd_orth, _, ht₂, hsurj, _, hform⟩ :=
    nonconvex_jointRange_normal_form hA hB a b p₀ q₀ hnc
  rcases Nat.eq_zero_or_pos p with hp0 | hp1
  · left
    have hp0' : ¬ (0 < p) := by omega
    refine ⟨d.1, d.2, t₂ * dPerp.1, t₂ * dPerp.2, k.1, k.2, ?_, ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · by_contra! h0; exact hd (Prod.ext h0.1 h0.2)
    · by_contra! h0
      have h1 : dPerp.1 = 0 := (mul_eq_zero.mp h0.1).resolve_left ht₂
      have h2 : dPerp.2 = 0 := (mul_eq_zero.mp h0.2).resolve_left ht₂
      exact hdPerp (Prod.ext h1 h2)
    · obtain ⟨x, hx⟩ := hsurj (fun i : Fin p ↦ (hp0 ▸ i).elim0, y)
      have hf := hform x
      have hsum0 : ∑ i : Fin p, ((hp0 ▸ i).elim0 : ℝ) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (hp0 ▸ i).elim0
      rw [hx, hsum0] at hf
      have hf1 := congrArg Prod.fst hf
      have hf2 := congrArg Prod.snd hf
      simp only [hp0', ↓reduceDIte, zero_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf1
      simp only [hp0', ↓reduceDIte, zero_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hf2
      refine ⟨x, ?_, ?_⟩ <;> linarith
    · refine ⟨(coord x).2, ?_⟩
      have hf := hform x
      have hsum0 : ∑ i : Fin p, ((coord x).1 i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (hp0 ▸ i).elim0
      rw [hsum0] at hf
      have hf1 := congrArg Prod.fst hf
      have hf2 := congrArg Prod.snd hf
      simp only [hp0', ↓reduceDIte, zero_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf1
      simp only [hp0', ↓reduceDIte, zero_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hf2
      refine ⟨?_, ?_⟩ <;> linarith
  · right
    exact exists_quadFun_lt_of_normal_form_pos hp1 hd hdPerp hd_orth ht₂ hsurj hform

end Papers.arxiv_2109_03001

end
