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

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2109_03001.BlockSchur

/-!
# Quadratic Zero-Finding on Hyperboloids and General Quadrics

This module provides the quadratic zero-locus connectivity and intermediate-value lemmas used in
the proof of Flores-Bazán and Opazo's planar joint-range convexity theorem in
`arXiv:2109.03001v1`, proved under standard Lean axioms:

1. **Symmetric bilinear identities and 1D intermediate value helpers**:
   quadratic expansion rules (`dotProduct_mulVec_comm_of_isSymm`, `quad_add`, `quad_sub`),
   polarization (`eq_smul_of_quad_eq`), continuity of `quadFun`, endpoint-unordered intermediate
   value theorem on `[a, b]`, sign constancy along zero-free paths (`same_sign_along_curve`), and
   asymptotic quadratic annihilation (`eq_zero_of_sq_le_linear`).
2. **Normalized diagonalized hyperboloid zero-finding**:
   for a diagonal signature matrix `Matrix.diagonal sgn` with `w ⬝ᵥ diagonal sgn *ᵥ w = 1`, if a
   symmetric quadratic function `quadFun A_w a_w c_w` takes strictly negative and strictly
   positive values on the locus and `A_w` is not a scalar multiple of `diagonal sgn`, then
   `quadFun A_w a_w c_w` vanishes at some point on the locus
   (`exists_zero_on_diag_hyperboloid_of_two_pos`, `exists_zero_on_diag_hyperboloid_of_one_pos`).
3. **General quadratic zero-finding on a quadric zero locus**:
   given symmetric `M_perp ≠ 0` and `M_par` with `quadFun M_perp l_perp c_perp` vanishing at `x₁`
   and `x₂` where `quadFun M_par l_par c_par` has opposite signs, either there exists a common
   zero `x₀` of both quadratic functions or `(M_perp, l_perp)` and `(M_par, l_par)` fall into the
   rank-one parallel-hyperplane obstruction (`exists_zero_on_quad_zero_locus`).

## Main declarations

- `Papers.arxiv_2109_03001.dotProduct_mulVec_comm_of_isSymm`,
  `Papers.arxiv_2109_03001.quad_add`, `Papers.arxiv_2109_03001.quad_sub`,
  `Papers.arxiv_2109_03001.eq_smul_of_quad_eq`: symmetric quadratic form identities and
  polarization.
- `Papers.arxiv_2109_03001.continuous_quadFun`,
  `Papers.arxiv_2109_03001.exists_eq_on_Icc_of_continuous`,
  `Papers.arxiv_2109_03001.eq_zero_of_sq_le_linear`,
  `Papers.arxiv_2109_03001.same_sign_along_curve`: continuity and one-dimensional intermediate
  value helpers.
- `Papers.arxiv_2109_03001.exists_zero_on_diag_hyperboloid_of_two_pos`,
  `Papers.arxiv_2109_03001.exists_zero_on_diag_hyperboloid_of_one_pos`: zero-finding on
  normalized diagonal hyperboloids.
- `Papers.arxiv_2109_03001.exists_zero_on_quad_zero_locus`: general quadric zero-finding
  dichotomy.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 3, Flores-Bazán–Opazo joint-range convexity theorem (`\label{Uconv}`, lines 217–226):
  supporting quadratic connectivity lemmas for `jointRange_convex_iff`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2109_03001

/-! ### Symmetric Quadratic Algebra and One-Dimensional IVT Helpers -/

/-- Symmetry commutation `x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x` for a symmetric real matrix `Q`. -/
lemma dotProduct_mulVec_comm_of_isSymm {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]

/-- Quadratic expansion of `(x + y) ⬝ᵥ Q *ᵥ (x + y)` for a symmetric real matrix `Q`. -/
lemma quad_add {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x y : n → ℝ) :
    (x + y) ⬝ᵥ Q *ᵥ (x + y) = x ⬝ᵥ Q *ᵥ x + 2 * (x ⬝ᵥ Q *ᵥ y) + y ⬝ᵥ Q *ᵥ y := by
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_comm_of_isSymm hQ y x]
  ring

/-- Quadratic expansion of `(x - y) ⬝ᵥ Q *ᵥ (x - y)` for a symmetric real matrix `Q`. -/
lemma quad_sub {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x y : n → ℝ) :
    (x - y) ⬝ᵥ Q *ᵥ (x - y) = x ⬝ᵥ Q *ᵥ x - 2 * (x ⬝ᵥ Q *ᵥ y) + y ⬝ᵥ Q *ᵥ y := by
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [dotProduct_mulVec_comm_of_isSymm hQ y x]
  ring

/-- Polarization equality: two symmetric real matrices `A` and `B` satisfying
`x ⬝ᵥ A *ᵥ x = α * (x ⬝ᵥ B *ᵥ x)` for all `x` satisfy `A = α • B`. -/
lemma eq_smul_of_quad_eq {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (α : ℝ)
    (h : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x = α * (x ⬝ᵥ B *ᵥ x)) :
    A = α • B := by
  classical
  let D : Matrix n n ℝ := A - α • B
  have hD : D.IsSymm := hA.sub (hB.smul α)
  have hD0 : ∀ x : n → ℝ, x ⬝ᵥ D *ᵥ x = 0 := fun x ↦ by
    simp only [D, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h x, sub_self]
  have hbilin : ∀ x y : n → ℝ, x ⬝ᵥ D *ᵥ y = 0 := fun x y ↦ by
    have hexp := quad_add hD x y
    rw [hD0 (x + y), hD0 x, hD0 y] at hexp
    linarith
  ext i j
  have hij := hbilin (Pi.single i 1) (Pi.single j 1)
  simp [D, Matrix.mulVec_single, single_dotProduct] at hij ⊢
  linarith

/-- Continuity of `quadFun A a p` on `n → ℝ`. -/
lemma continuous_quadFun {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ)
    (p : ℝ) : Continuous (quadFun A a p) := by
  have hEq : quadFun A a p = fun x : n → ℝ ↦
      (∑ i : n, x i * ∑ j : n, A i j * x j) + (∑ i : n, a i * x i) + p := by
    ext x
    simp [quadFun_apply, dotProduct, Matrix.mulVec]
  rw [hEq]
  fun_prop

/-- Endpoint-unordered intermediate value theorem on `Set.Icc a b`. -/
lemma exists_eq_on_Icc_of_continuous {ψ : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Set.Icc a b))
    (hy : (ψ a ≤ y ∧ y ≤ ψ b) ∨ (ψ b ≤ y ∧ y ≤ ψ a)) :
    ∃ s ∈ Set.Icc a b, ψ s = y := by
  rcases hy with h1 | h2
  · exact intermediate_value_Icc hab hcont h1
  · exact intermediate_value_Icc' hab hcont h2

/-- If `|K| * s ^ 2 ≤ C₁ * s + C₀` for all `s ≥ 1`, then `K = 0`. -/
lemma eq_zero_of_sq_le_linear {K C₁ C₀ : ℝ}
    (h : ∀ s : ℝ, 1 ≤ s → |K| * s ^ 2 ≤ C₁ * s + C₀) : K = 0 := by
  by_contra hK
  have hpos : 0 < |K| := abs_pos.mpr hK
  let s : ℝ := max 1 ((|C₁| + |C₀| + 1) / |K|)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : 0 ≤ s := by linarith
  have hKs : |C₁| + |C₀| + 1 ≤ |K| * s := by
    have := (div_le_iff₀ hpos).mp (le_max_right (1 : ℝ) ((|C₁| + |C₀| + 1) / |K|))
    linarith [show s * |K| = |K| * s by ring]
  have hbound := h s hs1
  have h1 : C₁ ≤ |C₁| := le_abs_self C₁
  have h2 : C₀ ≤ |C₀| := le_abs_self C₀
  have h3 : s * (|C₁| + |C₀| + 1) ≤ |K| * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hKs hs0
    linarith [show s * (|K| * s) = |K| * s ^ 2 by ring]
  nlinarith [abs_nonneg C₀]

/-- Along any continuous curve `γ` on `[0, 1]` lying inside a set `Z` where `F` never vanishes,
`0 < F (γ 0)` holds if and only if `0 < F (γ 1)`. -/
lemma same_sign_along_curve {α : Type*} [TopologicalSpace α] {Z : Set α} {F : α → ℝ}
    (hF : Continuous F) (hno : ∀ z ∈ Z, F z ≠ 0) {γ : ℝ → α}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1)) (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z) :
    0 < F (γ 0) ↔ 0 < F (γ 1) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hcomp : ContinuousOn (F ∘ γ) (Set.Icc 0 1) := hF.comp_continuousOn hγ_cont
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hnot
    have hne1 : F (γ 1) ≠ 0 := hno (γ 1) (hγ_mem 1 ⟨zero_le_one, le_rfl⟩)
    have hlt1 : F (γ 1) < 0 := lt_of_le_of_ne (not_lt.mp hnot) hne1
    obtain ⟨t, ht, hzero⟩ := exists_eq_on_Icc_of_continuous h01 hcomp
      (Or.inr ⟨hlt1.le, h0.le⟩)
    exact hno (γ t) (hγ_mem t ht) hzero
  · by_contra hnot
    have hne0 : F (γ 0) ≠ 0 := hno (γ 0) (hγ_mem 0 ⟨le_rfl, zero_le_one⟩)
    have hlt0 : F (γ 0) < 0 := lt_of_le_of_ne (not_lt.mp hnot) hne0
    obtain ⟨t, ht, hzero⟩ := exists_eq_on_Icc_of_continuous h01 hcomp
      (Or.inl ⟨hlt0.le, h1.le⟩)
    exact hno (γ t) (hγ_mem t ht) hzero

/-! ### Normalized Diagonalized Hyperboloid Zero-Finding -/

/-- Normalized diagonalized hyperboloid zero-finding when at least two positive coordinates
`i₁ ≠ i₂` belong to `S_pos`. -/
lemma exists_zero_on_diag_hyperboloid_of_two_pos {n : Type*} [Fintype n] [DecidableEq n]
    {sgn : n → ℝ} {S_pos S_neg : Finset n}
    (hquad : ∀ w : n → ℝ,
      w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = (∑ i ∈ S_pos, (w i) ^ 2) - ∑ i ∈ S_neg, (w i) ^ 2)
    {i₁ i₂ : n} (hi₁ : i₁ ∈ S_pos) (hi₂ : i₂ ∈ S_pos) (hne : i₁ ≠ i₂)
    (hdisj : Disjoint S_pos S_neg)
    {A_w : Matrix n n ℝ} {a_w : n → ℝ} {c_w : ℝ}
    {w₁ w₂ : n → ℝ} (hw₁ : w₁ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₁ = 1)
    (hw₂ : w₂ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₂ = 1)
    (hFw₁ : quadFun A_w a_w c_w w₁ < 0) (hFw₂ : 0 < quadFun A_w a_w c_w w₂) :
    ∃ w₀ : n → ℝ, w₀ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₀ = 1 ∧ quadFun A_w a_w c_w w₀ = 0 := by
  by_contra! hno
  let Z : Set (n → ℝ) := {w | w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = 1}
  let F : (n → ℝ) → ℝ := quadFun A_w a_w c_w
  have hF_cont : Continuous F := continuous_quadFun A_w a_w c_w
  have hnoZ : ∀ z ∈ Z, F z ≠ 0 := fun z hz ↦ hno z hz
  let e₁ : n → ℝ := Pi.single i₁ 1
  let e₂ : n → ℝ := Pi.single i₂ 1
  have hi₁_neg : i₁ ∉ S_neg := Finset.disjoint_left.mp hdisj hi₁
  have hi₂_neg : i₂ ∉ S_neg := Finset.disjoint_left.mp hdisj hi₂
  have hpair_mem : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a • e₁ + b • e₂ ∈ Z := fun a b hab ↦ by
    change (a • e₁ + b • e₂) ⬝ᵥ Matrix.diagonal sgn *ᵥ (a • e₁ + b • e₂) = 1
    rw [hquad]
    have hpos_sum : ∑ i ∈ S_pos, ((a • e₁ + b • e₂) i) ^ 2 = a ^ 2 + b ^ 2 := by
      have hsub : ({i₁, i₂} : Finset n) ⊆ S_pos := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj2
        · exact hi₁
        · rw [Finset.mem_singleton.mp hj2]; exact hi₂
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
        simp [e₁, e₂, hne, hne.symm]
      · intro j _ hjnot
        have hj1 : j ≠ i₁ := fun h ↦ hjnot (by simp [h])
        have hj2 : j ≠ i₂ := fun h ↦ hjnot (by simp [h])
        simp [e₁, e₂, hj1, hj2]
    have hneg_sum : ∑ i ∈ S_neg, ((a • e₁ + b • e₂) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i₁ := fun h ↦ hi₁_neg (h ▸ hj)
      have hj2 : j ≠ i₂ := fun h ↦ hi₂_neg (h ▸ hj)
      simp [e₁, e₂, hj1, hj2]
    rw [hpos_sum, hneg_sum, sub_zero, hab]
  have hchord : ∀ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = 1 → c₁ ≠ -1 →
      (0 < F (c₁ • e₁ + c₂ • e₂) ↔ 0 < F e₁) := fun c₁ c₂ hc hc1 ↦ by
    have h1c : 0 < 1 + c₁ := by
      have hle : -1 ≤ c₁ := by nlinarith [sq_nonneg c₂]
      exact lt_of_le_of_ne (by linarith) (by intro h; exact hc1 (by linarith))
    let N : ℝ → ℝ := fun t ↦ ((1 - t) * c₁ + t) ^ 2 + ((1 - t) * c₂) ^ 2
    have hN_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < N t := fun t ht ↦ by
      have hN_id : N t = (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + c₁) := by
        dsimp [N]
        linear_combination (1 - t) ^ 2 * hc
      rw [hN_id]
      by_cases ht_half : 1 - 2 * t = 0
      · have ht_eq : t = 1 / 2 := by linarith
        rw [ht_eq]
        linarith
      · have hsq : 0 < (1 - 2 * t) ^ 2 := sq_pos_of_ne_zero ht_half
        have hnn : 0 ≤ 2 * t * (1 - t) * (1 + c₁) :=
          mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])) h1c.le
        linarith
    let γ : ℝ → (n → ℝ) := fun t ↦
      (((1 - t) * c₁ + t) / Real.sqrt (N t)) • e₁ + (((1 - t) * c₂) / Real.sqrt (N t)) • e₂
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
      have hsqrt_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (N t) ≠ 0 :=
        fun t ht ↦ (Real.sqrt_pos.mpr (hN_pos t ht)).ne'
      have hN_cont : ContinuousOn (fun t ↦ Real.sqrt (N t)) (Set.Icc 0 1) :=
        Continuous.continuousOn (by dsimp [N]; fun_prop)
      refine ContinuousOn.add ?_ ?_
      · exact (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hN_cont hsqrt_ne).smul
          continuousOn_const
      · exact (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hN_cont hsqrt_ne).smul
          continuousOn_const
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z := fun t ht ↦ by
      refine hpair_mem _ _ ?_
      have hpos := hN_pos t ht
      have hsq : Real.sqrt (N t) ^ 2 = N t := Real.sq_sqrt hpos.le
      rw [div_pow, div_pow, ← add_div, hsq]
      exact div_self hpos.ne'
    have hγ0 : γ 0 = c₁ • e₁ + c₂ • e₂ := by
      have hN0 : N 0 = 1 := by dsimp [N]; simpa using hc
      simp [γ, hN0]
    have hγ1 : γ 1 = e₁ := by
      have hN1 : N 1 = 1 := by dsimp [N]; norm_num
      simp [γ, hN1]
    have hiff := same_sign_along_curve hF_cont hnoZ hγ_cont hγ_mem
    rwa [hγ0, hγ1] at hiff
  have hcircle : ∀ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = 1 →
      (0 < F (c₁ • e₁ + c₂ • e₂) ↔ 0 < F e₁) := fun c₁ c₂ hc ↦ by
    by_cases hc1 : c₁ = -1
    · subst hc1
      have hc2 : c₂ = 0 := by nlinarith
      subst hc2
      let M : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 + t ^ 2
      have hM_pos : ∀ t : ℝ, 0 < M t := fun t ↦ by
        have hid : M t = (1 - 2 * t) ^ 2 / 2 + 1 / 2 := by dsimp [M]; ring
        rw [hid]; positivity
      let γ : ℝ → (n → ℝ) := fun t ↦
        (-(1 - t) / Real.sqrt (M t)) • e₁ + (t / Real.sqrt (M t)) • e₂
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
        have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (M t) ≠ 0 :=
          fun t _ ↦ (Real.sqrt_pos.mpr (hM_pos t)).ne'
        have hMc : ContinuousOn (fun t ↦ Real.sqrt (M t)) (Set.Icc 0 1) :=
          Continuous.continuousOn (by dsimp [M]; fun_prop)
        exact ((ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hMc hne).smul
          continuousOn_const).add
          ((ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hMc hne).smul
            continuousOn_const)
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z := fun t _ ↦ by
        refine hpair_mem _ _ ?_
        have hpos := hM_pos t
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le]
        have : (-(1 - t)) ^ 2 + t ^ 2 = M t := by dsimp [M]; ring
        rw [this]
        exact div_self hpos.ne'
      have hγ0 : γ 0 = (-1 : ℝ) • e₁ + (0 : ℝ) • e₂ := by simp [γ, M]
      have hγ1 : γ 1 = (0 : ℝ) • e₁ + (1 : ℝ) • e₂ := by simp [γ, M]
      have h12 := same_sign_along_curve hF_cont hnoZ hγ_cont hγ_mem
      rw [hγ0, hγ1] at h12
      exact h12.trans (hchord 0 1 (by norm_num) (by norm_num))
    · exact hchord c₁ c₂ hc hc1
  have hconn : ∀ w ∈ Z, (0 < F w ↔ 0 < F e₁) := fun w hw ↦ by
    let C : ℝ := (w i₁) ^ 2 + (w i₂) ^ 2
    let S_rest : Finset n := (S_pos.erase i₁).erase i₂
    have hpos_split : ∑ j ∈ S_pos, (w j) ^ 2 = C + ∑ j ∈ S_rest, (w j) ^ 2 := by
      have hi₂' : i₂ ∈ S_pos.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
      rw [← Finset.add_sum_erase S_pos _ hi₁, ← Finset.add_sum_erase _ _ hi₂']
      dsimp [C, S_rest]
      ring
    have hw_eq : C + (∑ j ∈ S_rest, (w j) ^ 2 - ∑ j ∈ S_neg, (w j) ^ 2) = 1 := by
      have hz : w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = 1 := hw
      rw [hquad] at hz
      linarith
    let w_rest : n → ℝ := w - (w i₁) • e₁ - (w i₂) • e₂
    have hw_rest_i1 : w_rest i₁ = 0 := by simp [w_rest, e₁, e₂, hne]
    have hw_rest_i2 : w_rest i₂ = 0 := by simp [w_rest, e₁, e₂, hne.symm]
    have hw_rest_other : ∀ j : n, j ≠ i₁ → j ≠ i₂ → w_rest j = w j := fun j hj1 hj2 ↦ by
      simp [w_rest, e₁, e₂, hj1, hj2]
    have hw_decomp : w = (w i₁) • e₁ + (w i₂) • e₂ + w_rest := by
      ext j; simp [w_rest]
    by_cases hC0 : C = 0
    · have hw1_0 : w i₁ = 0 := by nlinarith [sq_nonneg (w i₁), sq_nonneg (w i₂)]
      have hw2_0 : w i₂ = 0 := by nlinarith [sq_nonneg (w i₁), sq_nonneg (w i₂)]
      let γ : ℝ → (n → ℝ) := fun t ↦ Real.sqrt (1 - (1 - t) ^ 2) • e₁ + (1 - t) • w_rest
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
        have hc1 : Continuous (fun t : ℝ ↦ Real.sqrt (1 - (1 - t) ^ 2)) := by fun_prop
        have hc2 : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
        exact (hc1.continuousOn.smul continuousOn_const).add
          (hc2.continuousOn.smul continuousOn_const)
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z := fun t ht ↦ by
        change γ t ⬝ᵥ Matrix.diagonal sgn *ᵥ γ t = 1
        rw [hquad]
        have hnn : 0 ≤ 1 - (1 - t) ^ 2 := by nlinarith [ht.1, ht.2]
        have hgi1 : γ t i₁ = Real.sqrt (1 - (1 - t) ^ 2) := by simp [γ, e₁, hw_rest_i1]
        have hgi2 : γ t i₂ = 0 := by simp [γ, e₁, hne.symm, hw_rest_i2]
        have hg_rest : ∑ j ∈ S_rest, (γ t j) ^ 2 = (1 - t) ^ 2 * ∑ j ∈ S_rest, (w j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [γ, e₁, hj1, hw_rest_other j hj1 hj2]
          ring
        have hg_neg : ∑ j ∈ S_neg, (γ t j) ^ 2 = (1 - t) ^ 2 * ∑ j ∈ S_neg, (w j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : j ≠ i₁ := fun h ↦ hi₁_neg (h ▸ hj)
          have hj2 : j ≠ i₂ := fun h ↦ hi₂_neg (h ▸ hj)
          simp [γ, e₁, hj1, hw_rest_other j hj1 hj2]
          ring
        have hg_pos : ∑ j ∈ S_pos, (γ t j) ^ 2 =
            (γ t i₁) ^ 2 + (γ t i₂) ^ 2 + ∑ j ∈ S_rest, (γ t j) ^ 2 := by
          have hi₂' : i₂ ∈ S_pos.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
          rw [← Finset.add_sum_erase S_pos _ hi₁, ← Finset.add_sum_erase _ _ hi₂']
          dsimp [S_rest]; ring
        rw [hg_pos, hgi1, hgi2, Real.sq_sqrt hnn, hg_rest, hg_neg]
        linear_combination (1 - t) ^ 2 * hw_eq - (1 - t) ^ 2 * hC0
      have hγ0 : γ 0 = w := by
        rw [hw_decomp, hw1_0, hw2_0]
        simp [γ]
      have hγ1 : γ 1 = e₁ := by simp [γ]
      have hiff := same_sign_along_curve hF_cont hnoZ hγ_cont hγ_mem
      rwa [hγ0, hγ1] at hiff
    · have hC_pos : 0 < C := lt_of_le_of_ne (by dsimp [C]; positivity) (Ne.symm hC0)
      let R_fn : ℝ → ℝ := fun t ↦ Real.sqrt (((1 - (1 - t) ^ 2) + (1 - t) ^ 2 * C) / C)
      let γ : ℝ → (n → ℝ) := fun t ↦
        R_fn t • ((w i₁) • e₁ + (w i₂) • e₂) + (1 - t) • w_rest
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
        have hc1 : Continuous R_fn := by dsimp [R_fn]; fun_prop
        have hc2 : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
        exact (hc1.continuousOn.smul continuousOn_const).add
          (hc2.continuousOn.smul continuousOn_const)
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z := fun t ht ↦ by
        change γ t ⬝ᵥ Matrix.diagonal sgn *ᵥ γ t = 1
        rw [hquad]
        have hnum_nn : 0 ≤ (1 - (1 - t) ^ 2) + (1 - t) ^ 2 * C :=
          add_nonneg (by nlinarith [ht.1, ht.2]) (mul_nonneg (sq_nonneg _) hC_pos.le)
        have hR_sq : (R_fn t) ^ 2 * C = (1 - (1 - t) ^ 2) + (1 - t) ^ 2 * C := by
          dsimp [R_fn]
          rw [Real.sq_sqrt (div_nonneg hnum_nn hC_pos.le), div_mul_cancel₀ _ hC_pos.ne']
        have hgi1 : γ t i₁ = R_fn t * w i₁ := by simp [γ, e₁, e₂, hne, hw_rest_i1]
        have hgi2 : γ t i₂ = R_fn t * w i₂ := by simp [γ, e₁, e₂, hne.symm, hw_rest_i2]
        have hg_rest : ∑ j ∈ S_rest, (γ t j) ^ 2 = (1 - t) ^ 2 * ∑ j ∈ S_rest, (w j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [γ, e₁, e₂, hj1, hj2, hw_rest_other j hj1 hj2]
          ring
        have hg_neg : ∑ j ∈ S_neg, (γ t j) ^ 2 = (1 - t) ^ 2 * ∑ j ∈ S_neg, (w j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : j ≠ i₁ := fun h ↦ hi₁_neg (h ▸ hj)
          have hj2 : j ≠ i₂ := fun h ↦ hi₂_neg (h ▸ hj)
          simp [γ, e₁, e₂, hj1, hj2, hw_rest_other j hj1 hj2]
          ring
        have hg_pos : ∑ j ∈ S_pos, (γ t j) ^ 2 =
            (γ t i₁) ^ 2 + (γ t i₂) ^ 2 + ∑ j ∈ S_rest, (γ t j) ^ 2 := by
          have hi₂' : i₂ ∈ S_pos.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
          rw [← Finset.add_sum_erase S_pos _ hi₁, ← Finset.add_sum_erase _ _ hi₂']
          dsimp [S_rest]; ring
        have hpair_sq : (γ t i₁) ^ 2 + (γ t i₂) ^ 2 = (R_fn t) ^ 2 * C := by
          rw [hgi1, hgi2]; dsimp [C]; ring
        rw [hg_pos, hpair_sq, hR_sq, hg_rest, hg_neg]
        linear_combination (1 - t) ^ 2 * hw_eq
      have hγ0 : γ 0 = w := by
        have hR0 : R_fn 0 = 1 := by
          dsimp [R_fn]
          have : ((1 - (1 - (0 : ℝ)) ^ 2) + (1 - 0) ^ 2 * C) / C = 1 := by
            field_simp [hC_pos.ne']
            ring
          rw [this, Real.sqrt_one]
        rw [hw_decomp]
        simp [γ, hR0, smul_add]
      let c₁ : ℝ := w i₁ / Real.sqrt C
      let c₂ : ℝ := w i₂ / Real.sqrt C
      have hγ1 : γ 1 = c₁ • e₁ + c₂ • e₂ := by
        have hR1 : R_fn 1 = 1 / Real.sqrt C := by
          dsimp [R_fn]
          have : ((1 - (1 - (1 : ℝ)) ^ 2) + (1 - 1) ^ 2 * C) / C = 1 / C := by ring
          rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
        simp [γ, hR1, c₁, c₂, smul_add, smul_smul, div_eq_inv_mul]
      have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
        dsimp [c₁, c₂]
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hC_pos.le]
        exact div_self hC_pos.ne'
      have hiff := same_sign_along_curve hF_cont hnoZ hγ_cont hγ_mem
      rw [hγ0, hγ1] at hiff
      exact hiff.trans (hcircle c₁ c₂ hc_sq)
  have h1 : 0 < F w₁ ↔ 0 < F e₁ := hconn w₁ hw₁
  have h2 : 0 < F w₂ ↔ 0 < F e₁ := hconn w₂ hw₂
  have : 0 < F w₁ := h1.mpr (h2.mp hFw₂)
  linarith

/-- Normalized diagonalized hyperboloid zero-finding when `S_pos = {i₀}` has cardinality `1` and
`A_w` is not a scalar multiple of `Matrix.diagonal sgn`. -/
lemma exists_zero_on_diag_hyperboloid_of_one_pos {n : Type*} [Fintype n] [DecidableEq n]
    {sgn : n → ℝ} {S_neg S_zero : Finset n} {i₀ : n}
    (hquad : ∀ w : n → ℝ,
      w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = (w i₀) ^ 2 - ∑ j ∈ S_neg, (w j) ^ 2)
    (hi₀_neg : i₀ ∉ S_neg) (hi₀_zero : i₀ ∉ S_zero)
    (hpart : ∀ j : n, j ≠ i₀ → j ∈ S_neg ∨ j ∈ S_zero)
    (hdisj_nz : Disjoint S_neg S_zero)
    {A_w : Matrix n n ℝ} (hA_w : A_w.IsSymm)
    (hindep : ∀ α : ℝ, A_w ≠ α • Matrix.diagonal sgn)
    {a_w : n → ℝ} {c_w : ℝ}
    {w₁ w₂ : n → ℝ} (hw₁ : w₁ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₁ = 1)
    (hw₂ : w₂ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₂ = 1)
    (hFw₁ : quadFun A_w a_w c_w w₁ < 0) (hFw₂ : 0 < quadFun A_w a_w c_w w₂) :
    ∃ w₀ : n → ℝ, w₀ ⬝ᵥ Matrix.diagonal sgn *ᵥ w₀ = 1 ∧ quadFun A_w a_w c_w w₀ = 0 := by
  by_contra! hno
  let Z : Set (n → ℝ) := {w | w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = 1}
  let e₀ : n → ℝ := Pi.single i₀ 1
  let N_neg : (n → ℝ) → ℝ := fun v ↦ ∑ j ∈ S_neg, (v j) ^ 2
  let φ_pos : (n → ℝ) → (n → ℝ) := fun v ↦ v + Real.sqrt (1 + N_neg v) • e₀
  let φ_neg : (n → ℝ) → (n → ℝ) := fun v ↦ v - Real.sqrt (1 + N_neg v) • e₀
  have hN_nonneg : ∀ v : n → ℝ, 0 ≤ N_neg v := fun v ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)
  have hφ_pos_mem : ∀ v : n → ℝ, v i₀ = 0 → φ_pos v ∈ Z := fun v hv0 ↦ by
    change φ_pos v ⬝ᵥ Matrix.diagonal sgn *ᵥ φ_pos v = 1
    rw [hquad]
    have hi : φ_pos v i₀ = Real.sqrt (1 + N_neg v) := by simp [φ_pos, e₀, hv0]
    have hsum : ∑ j ∈ S_neg, (φ_pos v j) ^ 2 = N_neg v := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ i₀ := fun h ↦ hi₀_neg (h ▸ hj)
      simp [φ_pos, e₀, hj0]
    rw [hi, hsum, Real.sq_sqrt (by linarith [hN_nonneg v])]
    ring
  have hφ_neg_mem : ∀ v : n → ℝ, v i₀ = 0 → φ_neg v ∈ Z := fun v hv0 ↦ by
    change φ_neg v ⬝ᵥ Matrix.diagonal sgn *ᵥ φ_neg v = 1
    rw [hquad]
    have hi : φ_neg v i₀ = -Real.sqrt (1 + N_neg v) := by simp [φ_neg, e₀, hv0]
    have hsum : ∑ j ∈ S_neg, (φ_neg v j) ^ 2 = N_neg v := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ i₀ := fun h ↦ hi₀_neg (h ▸ hj)
      simp [φ_neg, e₀, hj0]
    rw [hi, hsum, neg_sq, Real.sq_sqrt (by linarith [hN_nonneg v])]
    ring
  have hZ_decomp : ∀ z ∈ Z, z = φ_pos (z - (z i₀) • e₀) ∨ z = φ_neg (z - (z i₀) • e₀) :=
      fun z hz ↦ by
    let v : n → ℝ := z - (z i₀) • e₀
    have hv_sum : N_neg v = ∑ j ∈ S_neg, (z j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ i₀ := fun h ↦ hi₀_neg (h ▸ hj)
      simp [v, e₀, hj0]
    have hz_sq : (z i₀) ^ 2 = 1 + N_neg v := by
      have h1 : z ⬝ᵥ Matrix.diagonal sgn *ᵥ z = 1 := hz
      rw [hquad, ← hv_sum] at h1
      linarith
    have hsq_eq : (z i₀) ^ 2 = Real.sqrt (1 + N_neg v) ^ 2 := by
      rw [hz_sq, Real.sq_sqrt (by linarith [hN_nonneg v])]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · left
      ext j; dsimp [φ_pos]; rw [← hpos]; dsimp [v, e₀]; ring
    · right
      ext j; dsimp [φ_neg]
      rw [show Real.sqrt (1 + N_neg v) = -(z i₀) by linarith]
      dsimp [v, e₀]; ring
  have hF0_cont : Continuous (quadFun A_w a_w c_w) := continuous_quadFun A_w a_w c_w
  have hnoZ : ∀ z ∈ Z, quadFun A_w a_w c_w z ≠ 0 := fun z hz ↦ hno z hz
  have hpos_const : ∀ v : n → ℝ, v i₀ = 0 →
      (0 < quadFun A_w a_w c_w (φ_pos v) ↔ 0 < quadFun A_w a_w c_w (φ_pos 0)) := fun v hv0 ↦ by
    let γ : ℝ → (n → ℝ) := fun t ↦ φ_pos (t • v)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
      have hc : Continuous γ := by dsimp [γ, φ_pos, N_neg]; fun_prop
      exact hc.continuousOn
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z := fun t _ ↦
      hφ_pos_mem (t • v) (by simp [hv0])
    have hiff := same_sign_along_curve hF0_cont hnoZ hγ_cont hγ_mem
    simpa [γ] using hiff.symm
  have hneg_const : ∀ v : n → ℝ, v i₀ = 0 →
      (0 < quadFun A_w a_w c_w (φ_neg v) ↔ 0 < quadFun A_w a_w c_w (φ_neg 0)) := fun v hv0 ↦ by
    let γ : ℝ → (n → ℝ) := fun t ↦ φ_neg (t • v)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
      have hc : Continuous γ := by dsimp [γ, φ_neg, N_neg]; fun_prop
      exact hc.continuousOn
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Z := fun t _ ↦
      hφ_neg_mem (t • v) (by simp [hv0])
    have hiff := same_sign_along_curve hF0_cont hnoZ hγ_cont hγ_mem
    simpa [γ] using hiff.symm
  have hopp : (0 < quadFun A_w a_w c_w (φ_pos 0) ∧ quadFun A_w a_w c_w (φ_neg 0) < 0) ∨
      (quadFun A_w a_w c_w (φ_pos 0) < 0 ∧ 0 < quadFun A_w a_w c_w (φ_neg 0)) := by
    have hne_p : quadFun A_w a_w c_w (φ_pos 0) ≠ 0 := hnoZ _ (hφ_pos_mem 0 rfl)
    have hne_n : quadFun A_w a_w c_w (φ_neg 0) ≠ 0 := hnoZ _ (hφ_neg_mem 0 rfl)
    have hv1_0 : (w₁ - (w₁ i₀) • e₀) i₀ = 0 := by simp [e₀]
    have hv2_0 : (w₂ - (w₂ i₀) • e₀) i₀ = 0 := by simp [e₀]
    rcases lt_or_gt_of_ne hne_p with hp_lt | hp_gt
    · right
      refine ⟨hp_lt, ?_⟩
      rcases hZ_decomp w₂ hw₂ with hw₂_p | hw₂_n
      · exfalso
        rw [hw₂_p] at hFw₂
        have := (hpos_const _ hv2_0).mp hFw₂
        linarith
      · rw [hw₂_n] at hFw₂
        exact (hneg_const _ hv2_0).mp hFw₂
    · left
      refine ⟨hp_gt, ?_⟩
      by_contra hnot
      have hn_gt : 0 < quadFun A_w a_w c_w (φ_neg 0) :=
        lt_of_le_of_ne (not_lt.mp hnot) hne_n.symm
      rcases hZ_decomp w₁ hw₁ with hw₁_p | hw₁_n
      · rw [hw₁_p] at hFw₁
        have := (hpos_const _ hv1_0).mpr hp_gt
        linarith
      · rw [hw₁_n] at hFw₁
        have := (hneg_const _ hv1_0).mpr hn_gt
        linarith
  let ε : ℝ := if 0 < quadFun A_w a_w c_w (φ_pos 0) then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by
    by_cases h : 0 < quadFun A_w a_w c_w (φ_pos 0)
    · exact Or.inl (ite_eq_left_iff.mpr fun h' ↦ (h' h).elim)
    · exact Or.inr (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
  have hε_ne : ε ≠ 0 := by rcases hε_cases with h | h <;> rw [h] <;> norm_num
  let A' : Matrix n n ℝ := ε • A_w
  let a' : n → ℝ := ε • a_w
  let c' : ℝ := ε * c_w
  have hA'_symm : A'.IsSymm := hA_w.smul ε
  have hindep' : ∀ α : ℝ, A' ≠ α • Matrix.diagonal sgn := fun α hEq ↦ by
    rw [show A' = ε • A_w from rfl] at hEq
    have h1 : A_w = (ε⁻¹ * α) • Matrix.diagonal sgn := by
      calc A_w = ε⁻¹ • (ε • A_w) := by rw [smul_smul, inv_mul_cancel₀ hε_ne, one_smul]
        _ = ε⁻¹ • (α • Matrix.diagonal sgn) := by rw [hEq]
        _ = (ε⁻¹ * α) • Matrix.diagonal sgn := smul_smul _ _ _
    exact hindep (ε⁻¹ * α) h1
  have hbranch : ∀ v : n → ℝ, v i₀ = 0 →
      0 < quadFun A' a' c' (φ_pos v) ∧ quadFun A' a' c' (φ_neg v) < 0 := fun v hv0 ↦ by
    have hsmul_p := quadFun_smul ε A_w a_w c_w (φ_pos v)
    have hsmul_n := quadFun_smul ε A_w a_w c_w (φ_neg v)
    rw [show A' = ε • A_w from rfl, show a' = ε • a_w from rfl, show c' = ε * c_w from rfl,
      hsmul_p, hsmul_n]
    rcases hopp with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · have hε1 : ε = 1 := ite_eq_left_iff.mpr fun h' ↦ (h' hp).elim
      rw [hε1, one_mul, one_mul]
      refine ⟨(hpos_const v hv0).mpr hp, ?_⟩
      by_contra hnot
      have hne_v : quadFun A_w a_w c_w (φ_neg v) ≠ 0 := hnoZ _ (hφ_neg_mem v hv0)
      have hgt : 0 < quadFun A_w a_w c_w (φ_neg v) :=
        lt_of_le_of_ne (not_lt.mp hnot) hne_v.symm
      have := (hneg_const v hv0).mp hgt
      linarith
    · have hε_neg1 : ε = -1 := ite_eq_right_iff.mpr fun h' ↦ (not_lt.mpr hp.le h').elim
      rw [hε_neg1]
      refine ⟨?_, ?_⟩
      · by_contra hnot
        have hne_v : quadFun A_w a_w c_w (φ_pos v) ≠ 0 := hnoZ _ (hφ_pos_mem v hv0)
        have hgt : 0 < quadFun A_w a_w c_w (φ_pos v) :=
          lt_of_le_of_ne (by linarith) hne_v.symm
        have := (hpos_const v hv0).mp hgt
        linarith
      · have := (hneg_const v hv0).mpr hn
        linarith
  let α : ℝ := e₀ ⬝ᵥ A' *ᵥ e₀
  let L : (n → ℝ) → ℝ := fun v ↦ e₀ ⬝ᵥ A' *ᵥ v
  let R : (n → ℝ) → ℝ := fun v ↦ v ⬝ᵥ A' *ᵥ v
  have hexpand_pos : ∀ v : n → ℝ,
      quadFun A' a' c' (φ_pos v) =
        α * (1 + N_neg v) + 2 * Real.sqrt (1 + N_neg v) * L v + R v +
          a' ⬝ᵥ v + Real.sqrt (1 + N_neg v) * (a' ⬝ᵥ e₀) + c' := fun v ↦ by
    dsimp [φ_pos]
    rw [quad_add hA'_symm v _, dotProduct_add, dotProduct_smul,
      Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, dotProduct_mulVec_comm_of_isSymm hA'_symm v e₀]
    have hsq : Real.sqrt (1 + N_neg v) * (Real.sqrt (1 + N_neg v) * α) = α * (1 + N_neg v) := by
      have : Real.sqrt (1 + N_neg v) * Real.sqrt (1 + N_neg v) = 1 + N_neg v :=
        Real.mul_self_sqrt (by linarith [hN_nonneg v])
      calc Real.sqrt (1 + N_neg v) * (Real.sqrt (1 + N_neg v) * α)
          = (Real.sqrt (1 + N_neg v) * Real.sqrt (1 + N_neg v)) * α := by ring
        _ = α * (1 + N_neg v) := by rw [this, mul_comm]
    dsimp [α, L, R] at hsq ⊢
    linarith
  have hexpand_neg : ∀ v : n → ℝ,
      quadFun A' a' c' (φ_neg v) =
        α * (1 + N_neg v) - 2 * Real.sqrt (1 + N_neg v) * L v + R v +
          a' ⬝ᵥ v - Real.sqrt (1 + N_neg v) * (a' ⬝ᵥ e₀) + c' := fun v ↦ by
    dsimp [φ_neg]
    rw [sub_eq_add_neg, quad_add hA'_symm v _]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add, dotProduct_neg,
      dotProduct_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec_comm_of_isSymm hA'_symm v e₀]
    have hsq : Real.sqrt (1 + N_neg v) * (Real.sqrt (1 + N_neg v) * α) = α * (1 + N_neg v) := by
      have : Real.sqrt (1 + N_neg v) * Real.sqrt (1 + N_neg v) = 1 + N_neg v :=
        Real.mul_self_sqrt (by linarith [hN_nonneg v])
      calc Real.sqrt (1 + N_neg v) * (Real.sqrt (1 + N_neg v) * α)
          = (Real.sqrt (1 + N_neg v) * Real.sqrt (1 + N_neg v)) * α := by ring
        _ = α * (1 + N_neg v) := by rw [this, mul_comm]
    dsimp [α, L, R] at hsq ⊢
    linarith
  have hN_smul : ∀ (s : ℝ) (v : n → ℝ), N_neg (s • v) = s ^ 2 * N_neg v := fun s v ↦ by
    dsimp [N_neg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hR_smul : ∀ (s : ℝ) (v : n → ℝ), R (s • v) = s ^ 2 * R v := fun s v ↦ by
    dsimp [R]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hL_smul : ∀ (s : ℝ) (v : n → ℝ), L (s • v) = s * L v := fun s v ↦ by
    dsimp [L]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hR_eq : ∀ v : n → ℝ, v i₀ = 0 → R v = -α * N_neg v := fun v hv0 ↦ by
    suffices hK : α * N_neg v + R v = 0 by linarith
    refine eq_zero_of_sq_le_linear (C₁ := |a' ⬝ᵥ e₀| * Real.sqrt (N_neg v))
      (C₀ := |a' ⬝ᵥ e₀| + |α + c'|) fun s hs1 ↦ ?_
    have hs0 : 0 ≤ s := by linarith
    have hv_p : (s • v) i₀ = 0 := by simp [hv0]
    have hv_n : ((-s) • v) i₀ = 0 := by simp [hv0]
    have hp1 := (hbranch (s • v) hv_p).1
    have hp2 := (hbranch ((-s) • v) hv_n).1
    have hn1 := (hbranch (s • v) hv_p).2
    have hn2 := (hbranch ((-s) • v) hv_n).2
    rw [hexpand_pos, hN_smul, hL_smul, hR_smul, dotProduct_smul, smul_eq_mul] at hp1 hp2
    rw [hexpand_neg, hN_smul, hL_smul, hR_smul, dotProduct_smul, smul_eq_mul] at hn1 hn2
    have hneg_sq : (-s) ^ 2 = s ^ 2 := neg_sq s
    rw [hneg_sq] at hp2 hn2
    let rs : ℝ := Real.sqrt (1 + s ^ 2 * N_neg v)
    have hrs_nn : 0 ≤ rs := Real.sqrt_nonneg _
    have hrs_le : rs ≤ 1 + s * Real.sqrt (N_neg v) := by
      have hsq_nn : 0 ≤ 1 + s * Real.sqrt (N_neg v) :=
        add_nonneg zero_le_one (mul_nonneg hs0 (Real.sqrt_nonneg _))
      rw [← Real.sqrt_sq hsq_nn]
      refine Real.sqrt_le_sqrt ?_
      have h1 : Real.sqrt (N_neg v) ^ 2 = N_neg v := Real.sq_sqrt (hN_nonneg v)
      have h2 : 0 ≤ s * Real.sqrt (N_neg v) := mul_nonneg hs0 (Real.sqrt_nonneg _)
      nlinarith
    have hsum_pos : 0 < (α * N_neg v + R v) * s ^ 2 + rs * (a' ⬝ᵥ e₀) + (α + c') := by
      dsimp [rs]; linarith
    have hsum_neg : (α * N_neg v + R v) * s ^ 2 - rs * (a' ⬝ᵥ e₀) + (α + c') < 0 := by
      dsimp [rs]; linarith
    have habs_val : |α * N_neg v + R v| * s ^ 2 ≤ rs * |a' ⬝ᵥ e₀| + |α + c'| := by
      rcases le_or_gt 0 (α * N_neg v + R v) with hge | hlt
      · rw [abs_of_nonneg hge]
        have ha1 : a' ⬝ᵥ e₀ ≤ |a' ⬝ᵥ e₀| := le_abs_self _
        have hc1 : -(α + c') ≤ |α + c'| := neg_le_abs _
        have hm : rs * (a' ⬝ᵥ e₀) ≤ rs * |a' ⬝ᵥ e₀| := mul_le_mul_of_nonneg_left ha1 hrs_nn
        linarith
      · rw [abs_of_neg hlt]
        have ha1 : a' ⬝ᵥ e₀ ≤ |a' ⬝ᵥ e₀| := le_abs_self _
        have hc1 : α + c' ≤ |α + c'| := le_abs_self _
        have hm : rs * (a' ⬝ᵥ e₀) ≤ rs * |a' ⬝ᵥ e₀| := mul_le_mul_of_nonneg_left ha1 hrs_nn
        linarith [show -(α * N_neg v + R v) * s ^ 2 = -((α * N_neg v + R v) * s ^ 2) by ring]
    have hm2 : rs * |a' ⬝ᵥ e₀| ≤ (1 + s * Real.sqrt (N_neg v)) * |a' ⬝ᵥ e₀| :=
      mul_le_mul_of_nonneg_right hrs_le (abs_nonneg _)
    linarith
  have hL_neg_set : ∀ j ∈ S_neg, L (Pi.single j 1) = 0 := fun j hj ↦ by
    let v : n → ℝ := Pi.single j 1
    have hj0 : j ≠ i₀ := fun h ↦ hi₀_neg (h ▸ hj)
    have hv0 : v i₀ = 0 := by simp [v, hj0]
    have hNv : N_neg v = 1 := by
      dsimp [N_neg, v]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hnot; exact (hnot hj).elim
    have hRv : R v = -α := by rw [hR_eq v hv0, hNv, mul_one]
    refine eq_zero_of_sq_le_linear
      (C₁ := (|a' ⬝ᵥ v| + |a' ⬝ᵥ e₀|) / 2)
      (C₀ := (|a' ⬝ᵥ e₀| + |α + c'|) / 2) fun s hs1 ↦ ?_
    have hs0 : 0 ≤ s := by linarith
    have hsp0 : (s • v) i₀ = 0 := by simp [hv0]
    have hsn0 : ((-s) • v) i₀ = 0 := by simp [hv0]
    have hp_pos := (hbranch (s • v) hsp0).1
    have hp_neg := (hbranch ((-s) • v) hsn0).1
    rw [hexpand_pos, hN_smul, hL_smul, hR_smul, hNv, hRv, dotProduct_smul, smul_eq_mul]
      at hp_pos hp_neg
    have hneg_sq : (-s) ^ 2 = s ^ 2 := neg_sq s
    rw [hneg_sq] at hp_neg
    let rs : ℝ := Real.sqrt (1 + s ^ 2 * 1)
    have hrs_pos : 0 < rs := Real.sqrt_pos.mpr (by positivity)
    have hrs_ge : s ≤ rs := by
      rw [← Real.sqrt_sq hs0]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hrs_le : rs ≤ 1 + s := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + s)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1 : 0 < 2 * s * rs * L v + s * (a' ⬝ᵥ v) + rs * (a' ⬝ᵥ e₀) + (α + c') := by
      dsimp [rs] at *; linarith
    have h2 : 0 < -2 * s * rs * L v + -(s * (a' ⬝ᵥ v)) + rs * (a' ⬝ᵥ e₀) + (α + c') := by
      dsimp [rs] at *; linarith [sub_eq_add_neg (-2 * s * rs * L v) (s * (a' ⬝ᵥ v))]
    have hs_rs : s ^ 2 ≤ s * rs := by nlinarith
    have habs_L : 2 * (|L v| * s ^ 2) ≤ s * |a' ⬝ᵥ v| + rs * |a' ⬝ᵥ e₀| + |α + c'| := by
      have hm_prod : |L v| * s ^ 2 ≤ s * rs * |L v| := by
        calc |L v| * s ^ 2 = s ^ 2 * |L v| := mul_comm _ _
          _ ≤ (s * rs) * |L v| := mul_le_mul_of_nonneg_right hs_rs (abs_nonneg _)
      rcases le_or_gt 0 (L v) with hge | hlt
      · rw [abs_of_nonneg hge] at hm_prod ⊢
        have h_av : -(s * (a' ⬝ᵥ v)) ≤ s * |a' ⬝ᵥ v| := by
          have := mul_le_mul_of_nonneg_left (neg_le_abs (a' ⬝ᵥ v)) hs0
          linarith [show s * -(a' ⬝ᵥ v) = -(s * (a' ⬝ᵥ v)) by ring]
        have h_ae : rs * (a' ⬝ᵥ e₀) ≤ rs * |a' ⬝ᵥ e₀| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hrs_pos.le
        have h_ac : α + c' ≤ |α + c'| := le_abs_self _
        linarith
      · rw [abs_of_neg hlt] at hm_prod ⊢
        have h_av : s * (a' ⬝ᵥ v) ≤ s * |a' ⬝ᵥ v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hs0
        have h_ae : rs * (a' ⬝ᵥ e₀) ≤ rs * |a' ⬝ᵥ e₀| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hrs_pos.le
        have h_ac : α + c' ≤ |α + c'| := le_abs_self _
        linarith
    have h_ae_bound : rs * |a' ⬝ᵥ e₀| ≤ (1 + s) * |a' ⬝ᵥ e₀| :=
      mul_le_mul_of_nonneg_right hrs_le (abs_nonneg _)
    linarith
  have hL_zero_set : ∀ j ∈ S_zero, L (Pi.single j 1) = 0 := fun j hj ↦ by
    let v : n → ℝ := Pi.single j 1
    have hj0 : j ≠ i₀ := fun h ↦ hi₀_zero (h ▸ hj)
    have hv0 : v i₀ = 0 := by simp [v, hj0]
    have hj_not_neg : j ∉ S_neg := Finset.disjoint_right.mp hdisj_nz hj
    have hNv : N_neg v = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := fun h ↦ hj_not_neg (h ▸ hk)
      simp [v, hkj]
    have hRv : R v = 0 := by rw [hR_eq v hv0, hNv, mul_zero]
    have hp_lin : ∀ s : ℝ, 0 < s * (2 * L v + a' ⬝ᵥ v) + (a' ⬝ᵥ e₀ + α + c') := fun s ↦ by
      have hsp0 : (s • v) i₀ = 0 := by simp [hv0]
      have hp := (hbranch (s • v) hsp0).1
      rw [hexpand_pos, hN_smul, hL_smul, hR_smul, hNv, hRv, dotProduct_smul, smul_eq_mul] at hp
      have hsq1 : Real.sqrt (1 + s ^ 2 * 0) = 1 := by simp
      rw [hsq1] at hp
      linarith
    have hn_lin : ∀ s : ℝ, s * (-2 * L v + a' ⬝ᵥ v) + (-a' ⬝ᵥ e₀ + α + c') < 0 := fun s ↦ by
      have hsn0 : (s • v) i₀ = 0 := by simp [hv0]
      have hn := (hbranch (s • v) hsn0).2
      rw [hexpand_neg, hN_smul, hL_smul, hR_smul, hNv, hRv, dotProduct_smul, smul_eq_mul] at hn
      have hsq1 : Real.sqrt (1 + s ^ 2 * 0) = 1 := by simp
      rw [hsq1] at hn
      have heq_lhs : s * (-2 * L v + a' ⬝ᵥ v) + (-a' ⬝ᵥ e₀ + α + c') =
          α * (1 + s ^ 2 * 0) - 2 * 1 * (s * L v) + s ^ 2 * 0 +
            s * (a' ⬝ᵥ v) - 1 * (a' ⬝ᵥ e₀) + c' := by
        simp only [mul_zero, add_zero, mul_one, one_mul, sub_eq_add_neg, mul_add, mul_neg,
          neg_mul, mul_left_comm, neg_dotProduct]
        linarith
      rwa [heq_lhs]
    have hc1 : 2 * L v + a' ⬝ᵥ v = 0 := by
      by_contra hc
      have h1 := hp_lin (-((a' ⬝ᵥ e₀ + α + c') + 1) / (2 * L v + a' ⬝ᵥ v))
      rw [div_mul_cancel₀ _ hc] at h1
      linarith
    have hc2 : -2 * L v + a' ⬝ᵥ v = 0 := by
      by_contra hc
      have h2 := hn_lin ((-(-a' ⬝ᵥ e₀ + α + c') + 1) / (-2 * L v + a' ⬝ᵥ v))
      rw [div_mul_cancel₀ _ hc] at h2
      linarith
    linarith
  have hL_all : ∀ j : n, j ≠ i₀ → L (Pi.single j 1) = 0 := fun j hj0 ↦ by
    rcases hpart j hj0 with hj_neg | hj_zero
    · exact hL_neg_set j hj_neg
    · exact hL_zero_set j hj_zero
  have hA'_eq : A' = α • Matrix.diagonal sgn := by
    refine eq_smul_of_quad_eq hA'_symm (Matrix.isSymm_diagonal sgn) α fun w ↦ ?_
    let v : n → ℝ := w - (w i₀) • e₀
    have hv0 : v i₀ = 0 := by simp [v, e₀]
    have hw_decomp : w = (w i₀) • e₀ + v := by ext j; simp [v]
    have hLv : L v = 0 := by
      have hv_sum : v = ∑ j : n, v j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      calc L v = e₀ ⬝ᵥ A' *ᵥ (∑ j : n, v j • Pi.single j (1 : ℝ)) := by
            conv_lhs => rw [hv_sum]
        _ = ∑ j : n, v j * L (Pi.single j 1) := by
            simp only [L, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
              smul_eq_mul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj : j = i₀
            · subst hj; simp [hv0]
            · simp [hL_all j hj]
    have he₀_quad : ((w i₀) • e₀) ⬝ᵥ A' *ᵥ ((w i₀) • e₀) = α * (w i₀) ^ 2 := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, α]
      ring
    have hcross : ((w i₀) • e₀) ⬝ᵥ A' *ᵥ v = 0 := by
      simp only [smul_dotProduct, smul_eq_mul, L] at hLv ⊢
      rw [hLv, mul_zero]
    have hw_diag : w ⬝ᵥ Matrix.diagonal sgn *ᵥ w = (w i₀) ^ 2 - N_neg v := by
      rw [hquad]
      have hN_w : N_neg v = ∑ j ∈ S_neg, (w j) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ i₀ := fun h ↦ hi₀_neg (h ▸ hj)
        simp [v, e₀, hj0]
      rw [hN_w]
    calc w ⬝ᵥ A' *ᵥ w
        = ((w i₀) • e₀ + v) ⬝ᵥ A' *ᵥ ((w i₀) • e₀ + v) := by conv_lhs => rw [hw_decomp]
      _ = α * (w i₀) ^ 2 + 2 * 0 + R v := by rw [quad_add hA'_symm, he₀_quad, hcross]
      _ = α * ((w i₀) ^ 2 - N_neg v) := by rw [hR_eq v hv0]; ring
      _ = α * (w ⬝ᵥ Matrix.diagonal sgn *ᵥ w) := by rw [hw_diag]
  exact hindep' α hA'_eq

end Papers.arxiv_2109_03001

end
