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
import Papers.arxiv_2109_03001.QuadricZeroLocus

/-!
# Joint-Range Convexity Characterization

This module formalizes the complete planar joint-range convexity criterion of Flores-Bazán and Opazo
for pairs of inhomogeneous real quadratic functions in `arXiv:2109.03001v1`, proved under standard
Lean axioms (the nonconvex normal-form decomposition and simultaneous unboundedness analysis are
formalized in `Papers.arxiv_2109_03001.NonconvexNormalForm`):

1. **Flores-Bazán–Opazo joint-range convexity characterization (`jointRange_convex_iff`)**:
   for symmetric matrices `A, B : Matrix n n ℝ`, vectors `a, b : n → ℝ`, and scalars `p₀, q₀ : ℝ`,
   the planar joint range `jointRange (quadFun A a p₀) (quadFun B b q₀)` is convex if and only if
   for every nonzero direction `d : ℝ × ℝ`, at least one of four algebraic conditions holds:
   existence of a common kernel vector of `A` and `B` where `linearPart a b` does not vanish,
   linear independence `d.1 • B ≠ d.2 • A`, omission `-d ∉ Set.range (homogPart A B)`, or
   existence of a preimage `homogPart A B x = -d` satisfying
   `d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x)`.
2. **Recovery of Dines's theorem (`dines_of_jointRange_convex_iff`)**:
   when `a = 0`, `b = 0`, `p₀ = 0`, and `q₀ = 0`, the joint-range convexity characterization
   immediately specializes to Dines's convexity theorem for pairs of homogeneous quadratic forms.

## Main declarations

- `Papers.arxiv_2109_03001.jointRange_convex_iff`: Flores-Bazán–Opazo necessary and sufficient
  condition for convexity of `jointRange (quadFun A a p₀) (quadFun B b q₀)`.
- `Papers.arxiv_2109_03001.dines_of_jointRange_convex_iff`: Dines's theorem deduced directly as
  the homogeneous specialization of `jointRange_convex_iff`.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 3, Flores-Bazán–Opazo theorem (`\label{Uconv}`, lines 217–226):
  `jointRange_convex_iff`.
- Section 3, recovery of Dines's theorem (line 227): `dines_of_jointRange_convex_iff`.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2109_03001

/-! ### Planar Frames and Collinear Square Completion -/

private lemma norm_sq_pos_of_ne_zero {d : ℝ × ℝ} (hd : d ≠ 0) :
    0 < d.1 ^ 2 + d.2 ^ 2 := by
  by_cases h1 : d.1 = 0
  · have h2 : d.2 ≠ 0 := fun h2 ↦ hd (Prod.ext h1 h2)
    positivity
  · positivity

private lemma orthog_basis_inj {d : ℝ × ℝ} (hd : d ≠ 0) {r₁ s₁ r₂ s₂ : ℝ}
    (h : r₁ • d + s₁ • (-d.2, d.1) = r₂ • d + s₂ • (-d.2, d.1)) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hnd : 0 < d.1 ^ 2 + d.2 ^ 2 := norm_sq_pos_of_ne_zero hd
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

private lemma mem_range_mulVec_of_ker_orthog {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) {u : n → ℝ} (hu : ∀ x : n → ℝ, Q *ᵥ x = 0 → u ⬝ᵥ x = 0) :
    u ∈ Set.range Q.mulVec := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hQ
  have hEq : Q + (0 : ℝ) • (1 : Matrix n n ℝ) = Q := by simp
  rw [← hEq, mem_range_add_smul_one_mulVec_iff hQ 0 u]
  intro i hi
  have hev : hH.eigenvalues i = 0 := by linarith
  let v : n → ℝ := ⇑(hH.eigenvectorBasis i)
  have hQv : Q *ᵥ v = 0 := by
    rw [hH.mulVec_eigenvectorBasis i, hev, zero_smul]
  rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  exact hu v hQv

/-- Shared square-completion reduction when `d.1 • B = d.2 • A` and no common kernel vector of
`A` and `B` has nonzero `linearPart a b`. -/
private lemma colinear_complete_square {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} (p₀ q₀ : ℝ) {d : ℝ × ℝ} (hd : d ≠ 0)
    (hcol : d.1 • B = d.2 • A)
    (hker : ∀ x : n → ℝ, A *ᵥ x = 0 → B *ᵥ x = 0 → linearPart a b x = 0) :
    ∃ (Q : Matrix n n ℝ) (β x_c : n → ℝ) (k : ℝ × ℝ),
      Q.IsSymm ∧
      A = d.1 • Q ∧
      B = d.2 • Q ∧
      (∀ x : n → ℝ, homogPart A B x = (x ⬝ᵥ Q *ᵥ x) • d) ∧
      (∀ x : n → ℝ, Q *ᵥ x = 0 → β ⬝ᵥ x = 0) ∧
      (∀ x : n → ℝ, d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x) ↔ β ⬝ᵥ x = 0) ∧
      (∀ z : n → ℝ,
        (quadFun A a p₀ (z - x_c), quadFun B b q₀ (z - x_c)) =
          (z ⬝ᵥ Q *ᵥ z) • d + (β ⬝ᵥ z) • (-d.2, d.1) + k) := by
  let nd : ℝ := d.1 ^ 2 + d.2 ^ 2
  have hnd : 0 < nd := norm_sq_pos_of_ne_zero hd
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
            have hdiv : (d.1 ^ 2 + d.2 ^ 2) / nd = 1 := div_self hnd.ne'
            rw [hdiv, one_smul]
      _ = ((d.1 ^ 2) / nd) • A + ((d.2 ^ 2) / nd) • A := by
            rw [add_div, add_smul]
      _ = d.1 • Q := by
            dsimp [Q]
            rw [smul_add, h1, smul_smul]
            congr 2
            ring
  have hBQ : B = d.2 • Q := by
    have h1 : d.2 • ((d.1 / nd) • A) = ((d.1 ^ 2) / nd) • B := by
      calc d.2 • ((d.1 / nd) • A)
          = (d.1 / nd) • (d.2 • A) := smul_comm _ _ _
        _ = (d.1 / nd) • (d.1 • B) := by rw [← hcol]
        _ = ((d.1 ^ 2) / nd) • B := by rw [smul_smul]; congr 1; ring
    calc B
        = ((d.1 ^ 2 + d.2 ^ 2) / nd) • B := by
            have hdiv : (d.1 ^ 2 + d.2 ^ 2) / nd = 1 := div_self hnd.ne'
            rw [hdiv, one_smul]
      _ = ((d.1 ^ 2) / nd) • B + ((d.2 ^ 2) / nd) • B := by
            rw [add_div, add_smul]
      _ = d.2 • Q := by
            dsimp [Q]
            rw [smul_add, h1, smul_smul]
            congr 2
            ring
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
      field_simp [hnd.ne']
      dsimp [nd]
      ring
    · simp only [linearPart_apply, α, β, add_dotProduct, smul_dotProduct, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul]
      field_simp [hnd.ne']
      dsimp [nd]
      ring
  have hβ_iff : ∀ x : n → ℝ, d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x) ↔ β ⬝ᵥ x = 0 := fun x ↦ by
    have hcalc : nd * (β ⬝ᵥ x) = d.1 * (b ⬝ᵥ x) - d.2 * (a ⬝ᵥ x) := by
      simp only [β, add_dotProduct, smul_dotProduct, smul_eq_mul]
      field_simp [hnd.ne']
      ring
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : nd * (β ⬝ᵥ x) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hnd.ne'
    · rw [h, mul_zero] at hcalc
      linarith
  have hkerQ : ∀ x : n → ℝ, Q *ᵥ x = 0 → α ⬝ᵥ x = 0 ∧ β ⬝ᵥ x = 0 := fun x hxQ ↦ by
    have hxA : A *ᵥ x = 0 := by rw [hAQ, Matrix.smul_mulVec, hxQ, smul_zero]
    have hxB : B *ᵥ x = 0 := by rw [hBQ, Matrix.smul_mulVec, hxQ, smul_zero]
    have h0 := hker x hxA hxB
    rw [linearPart_apply] at h0
    have ha0 : a ⬝ᵥ x = 0 := congrArg Prod.fst h0
    have hb0 : b ⬝ᵥ x = 0 := congrArg Prod.snd h0
    refine ⟨?_, ?_⟩ <;> simp [α, β, add_dotProduct, smul_dotProduct, ha0, hb0]
  have hα_range : (1 / 2 : ℝ) • α ∈ Set.range Q.mulVec :=
    mem_range_mulVec_of_ker_orthog hQ fun x hxQ ↦ by
      rw [smul_dotProduct, (hkerQ x hxQ).1, smul_zero]
  obtain ⟨x_c, hxc⟩ := hα_range
  let k : ℝ × ℝ := (p₀, q₀) - (x_c ⬝ᵥ Q *ᵥ x_c) • d - (β ⬝ᵥ x_c) • (-d.2, d.1)
  refine ⟨Q, β, x_c, k, hQ, hAQ, hBQ, hhomog, fun x hxQ ↦ (hkerQ x hxQ).2, hβ_iff, fun z ↦ ?_⟩
  rw [quadFun_pair_eq, hhomog (z - x_c), hlin (z - x_c)]
  have hzx : z ⬝ᵥ Q *ᵥ x_c = (1 / 2 : ℝ) * (α ⬝ᵥ z) := by
    rw [hxc, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hxx : x_c ⬝ᵥ Q *ᵥ x_c = (1 / 2 : ℝ) * (α ⬝ᵥ x_c) := by
    rw [hxc, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hquad_id : (z - x_c) ⬝ᵥ Q *ᵥ (z - x_c) + α ⬝ᵥ (z - x_c) =
      z ⬝ᵥ Q *ᵥ z - x_c ⬝ᵥ Q *ᵥ x_c := by
    rw [quad_sub hQ z x_c, dotProduct_sub, hzx, hxx]
    ring
  have hlin_id : β ⬝ᵥ (z - x_c) = β ⬝ᵥ z - β ⬝ᵥ x_c := dotProduct_sub β z x_c
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, k, hlin_id]
    have := congrArg (· * d.1) hquad_id
    linarith
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, k, hlin_id]
    have := congrArg (· * d.2) hquad_id
    linarith

private lemma continuousOn_quad_line {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (z w : n → ℝ) (a b : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (z + s • w) ⬝ᵥ Q *ᵥ (z + s • w)) (Set.Icc a b) := by
  have hc : Continuous (fun s : ℝ ↦ quadFun Q 0 0 (z + s • w)) :=
    (continuous_quadFun Q 0 0).comp (by fun_prop)
  simpa using hc.continuousOn

private lemma quad_line_exists_of_pos {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {z w : n → ℝ} {target : ℝ} (hw : w ⬝ᵥ Q *ᵥ w = 1) (hlt : z ⬝ᵥ Q *ᵥ z < target) :
    ∃ s : ℝ, (z + s • w) ⬝ᵥ Q *ᵥ (z + s • w) = target := by
  let C₁ : ℝ := 2 * (z ⬝ᵥ Q *ᵥ w)
  let C₀ : ℝ := z ⬝ᵥ Q *ᵥ z
  let S : ℝ := |C₁| + |target - C₀| + 1
  have hS_pos : 0 < S := by dsimp [S]; positivity
  let ψ : ℝ → ℝ := fun s ↦ (z + s • w) ⬝ᵥ Q *ᵥ (z + s • w)
  have hψ_eval : ∀ s : ℝ, ψ s = s ^ 2 + C₁ * s + C₀ := fun s ↦ by
    dsimp [ψ, C₁, C₀]
    rw [quad_add hQ, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw]
    ring
  have hψ0 : ψ 0 ≤ target := by rw [hψ_eval]; dsimp [C₀]; linarith
  have hψS : target ≤ ψ S := by
    rw [hψ_eval]
    have h1 : -C₁ ≤ |C₁| := neg_le_abs C₁
    have h2 : target - C₀ ≤ |target - C₀| := le_abs_self (target - C₀)
    have hS1 : 1 ≤ S := by dsimp [S]; linarith [abs_nonneg C₁, abs_nonneg (target - C₀)]
    have hC1 : -(C₁ * S) ≤ |C₁| * S := by
      have hmul := mul_le_mul_of_nonneg_right h1 hS_pos.le
      linarith
    have hC0 : target - C₀ ≤ |target - C₀| * S := by
      have hnn : 0 ≤ |target - C₀| := abs_nonneg _
      nlinarith
    have hS_sq : S ^ 2 = |C₁| * S + |target - C₀| * S + S := by dsimp [S]; ring
    linarith
  obtain ⟨s_star, _, hs_star⟩ := exists_eq_on_Icc_of_continuous hS_pos.le
    (continuousOn_quad_line Q z w 0 S) (Or.inl ⟨hψ0, hψS⟩)
  exact ⟨s_star, hs_star⟩

private lemma quad_line_exists_of_neg {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {z w : n → ℝ} {target : ℝ} (hw : w ⬝ᵥ Q *ᵥ w = -1) (hgt : target < z ⬝ᵥ Q *ᵥ z) :
    ∃ s : ℝ, (z + s • w) ⬝ᵥ Q *ᵥ (z + s • w) = target := by
  let C₁ : ℝ := 2 * (z ⬝ᵥ Q *ᵥ w)
  let C₀ : ℝ := z ⬝ᵥ Q *ᵥ z
  let S : ℝ := |C₁| + |C₀ - target| + 1
  have hS_pos : 0 < S := by dsimp [S]; positivity
  let ψ : ℝ → ℝ := fun s ↦ (z + s • w) ⬝ᵥ Q *ᵥ (z + s • w)
  have hψ_eval : ∀ s : ℝ, ψ s = -s ^ 2 + C₁ * s + C₀ := fun s ↦ by
    dsimp [ψ, C₁, C₀]
    rw [quad_add hQ, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw]
    ring
  have hψ0 : target ≤ ψ 0 := by rw [hψ_eval]; dsimp [C₀]; linarith
  have hψS : ψ S ≤ target := by
    rw [hψ_eval]
    have h1 : C₁ ≤ |C₁| := le_abs_self C₁
    have h2 : C₀ - target ≤ |C₀ - target| := le_abs_self _
    have hS1 : 1 ≤ S := by dsimp [S]; linarith [abs_nonneg C₁, abs_nonneg (C₀ - target)]
    have hC1 : C₁ * S ≤ |C₁| * S := mul_le_mul_of_nonneg_right h1 hS_pos.le
    have hC0 : C₀ - target ≤ |C₀ - target| * S := by
      have hnn : 0 ≤ |C₀ - target| := abs_nonneg _
      nlinarith
    have hS_sq : S ^ 2 = |C₁| * S + |C₀ - target| * S + S := by dsimp [S]; ring
    linarith
  obtain ⟨s_star, _, hs_star⟩ := exists_eq_on_Icc_of_continuous hS_pos.le
    (continuousOn_quad_line Q z w 0 S) (Or.inr ⟨hψS, hψ0⟩)
  exact ⟨s_star, hs_star⟩

/-! ### Flores-Bazán–Opazo Joint-Range Convexity Theorem -/

/-- **Flores-Bazán–Opazo theorem**: for symmetric matrices `A, B : Matrix n n ℝ`, vectors
`a, b : n → ℝ`, and constants `p₀, q₀ : ℝ`, the planar joint range
`jointRange (quadFun A a p₀) (quadFun B b q₀)` is convex in `ℝ × ℝ` if and only if for every
nonzero direction `d : ℝ × ℝ`, at least one of four conditions `(A1)`–`(A4)` holds:
- `(A1)` there exists `x` with `A *ᵥ x = 0`, `B *ᵥ x = 0`, and `linearPart a b x ≠ 0`;
- `(A2)` `d.1 • B ≠ d.2 • A`;
- `(A3)` `-d ∉ Set.range (homogPart A B)`;
- `(A4)` there exists `x` with `homogPart A B x = -d` and `d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x)`. -/
theorem jointRange_convex_iff {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (a b : n → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointRange (quadFun A a p₀) (quadFun B b q₀)) ↔
      ∀ d : ℝ × ℝ, d ≠ 0 →
        (∃ x : n → ℝ, A *ᵥ x = 0 ∧ B *ᵥ x = 0 ∧ linearPart a b x ≠ 0) ∨
        d.1 • B ≠ d.2 • A ∨
        -d ∉ Set.range (homogPart A B) ∨
        ∃ x : n → ℝ, homogPart A B x = -d ∧ d.1 * (b ⬝ᵥ x) = d.2 * (a ⬝ᵥ x) := by
  let F : (n → ℝ) → ℝ × ℝ := fun x ↦ (quadFun A a p₀ x, quadFun B b q₀ x)
  refine ⟨fun hconv d hd ↦ ?_, fun hrhs ↦ ?_⟩
  · by_cases hA1 : ∃ x : n → ℝ, A *ᵥ x = 0 ∧ B *ᵥ x = 0 ∧ linearPart a b x ≠ 0
    · exact Or.inl hA1
    by_cases hA2 : d.1 • B ≠ d.2 • A
    · exact Or.inr (Or.inl hA2)
    by_cases hA3 : -d ∉ Set.range (homogPart A B)
    · exact Or.inr (Or.inr (Or.inl hA3))
    push Not at hA1 hA2 hA3
    obtain ⟨Q, β, x_c, k, _, _, _, hhomog, _, hβ_iff, hform⟩ :=
      colinear_complete_square hA hB p₀ q₀ hd hA2 hA1
    obtain ⟨x₀, hx₀⟩ := hA3
    have hq₀ : x₀ ⬝ᵥ Q *ᵥ x₀ = -1 := by
      have h1 : (x₀ ⬝ᵥ Q *ᵥ x₀) • d + (0 : ℝ) • (-d.2, d.1) =
          (-1 : ℝ) • d + (0 : ℝ) • (-d.2, d.1) := by
        simp only [zero_smul, add_zero]
        rw [← hhomog x₀, hx₀, neg_one_smul]
      exact (orthog_basis_inj hd h1).1
    have hq_neg : (-x₀) ⬝ᵥ Q *ᵥ (-x₀) = -1 := by
      simp [Matrix.mulVec_neg, hq₀]
    have hP1 : (-1 : ℝ) • d + (β ⬝ᵥ x₀) • (-d.2, d.1) + k ∈
        jointRange (quadFun A a p₀) (quadFun B b q₀) :=
      ⟨x₀ - x_c, (hform x₀).trans (by rw [hq₀])⟩
    have hP2 : (-1 : ℝ) • d + (-(β ⬝ᵥ x₀)) • (-d.2, d.1) + k ∈
        jointRange (quadFun A a p₀) (quadFun B b q₀) :=
      ⟨-x₀ - x_c, (hform (-x₀)).trans (by rw [hq_neg, dotProduct_neg])⟩
    have hmid : (1 / 2 : ℝ) • ((-1 : ℝ) • d + (β ⬝ᵥ x₀) • (-d.2, d.1) + k) +
        (1 / 2 : ℝ) • ((-1 : ℝ) • d + (-(β ⬝ᵥ x₀)) • (-d.2, d.1) + k) ∈
        jointRange (quadFun A a p₀) (quadFun B b q₀) :=
      hconv hP1 hP2 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x₁, hx₁⟩ := hmid
    let z₁ : n → ℝ := x₁ + x_c
    have hz₁_sub : z₁ - x_c = x₁ := add_sub_cancel_right x₁ x_c
    have hF_z₁ : (z₁ ⬝ᵥ Q *ᵥ z₁) • d + (β ⬝ᵥ z₁) • (-d.2, d.1) + k = (-1 : ℝ) • d + k := by
      rw [← hform z₁, hz₁_sub]
      change F x₁ = (-1 : ℝ) • d + k
      calc F x₁
          = (1 / 2 : ℝ) • ((-1 : ℝ) • d + (β ⬝ᵥ x₀) • (-d.2, d.1) + k) +
              (1 / 2 : ℝ) • ((-1 : ℝ) • d + (-(β ⬝ᵥ x₀)) • (-d.2, d.1) + k) := hx₁
        _ = (-1 : ℝ) • d + (0 : ℝ) • (-d.2, d.1) + k := by
              ext <;> simp <;> ring
        _ = (-1 : ℝ) • d + k := by simp
    have hcancel : (z₁ ⬝ᵥ Q *ᵥ z₁) • d + (β ⬝ᵥ z₁) • (-d.2, d.1) =
        (-1 : ℝ) • d + (0 : ℝ) • (-d.2, d.1) := by
      have hk := congrArg (· - k) hF_z₁
      simpa [add_sub_cancel_right] using hk
    obtain ⟨hqz₁, hβz₁⟩ := orthog_basis_inj hd hcancel
    refine Or.inr (Or.inr (Or.inr ⟨z₁, ?_, (hβ_iff z₁).mpr hβz₁⟩))
    rw [hhomog z₁, hqz₁, neg_one_smul]
  · rintro y₁ ⟨x₁, rfl⟩ y₂ ⟨x₂, rfl⟩ s t hs ht hst
    by_cases hs0 : s = 0
    · subst hs0
      have ht1 : t = 1 := by linarith
      subst ht1
      exact ⟨x₂, by simp⟩
    by_cases ht0 : t = 0
    · subst ht0
      have hs1 : s = 1 := by linarith
      subst hs1
      exact ⟨x₁, by simp⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have ht_lt_one : t < 1 := by linarith
    have hs_eq : s = 1 - t := by linarith
    by_cases hy_eq : F x₁ = F x₂
    · refine ⟨x₁, ?_⟩
      change F x₁ = s • F x₁ + t • F x₂
      rw [← hy_eq, ← add_smul, hst, one_smul]
    let d : ℝ × ℝ := F x₂ - F x₁
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hy_eq)
    have hnd : 0 < d.1 ^ 2 + d.2 ^ 2 := norm_sq_pos_of_ne_zero hd
    have hy_target : s • F x₁ + t • F x₂ = F x₁ + t • d := by
      rw [hs_eq]
      dsimp [d]
      ext <;> simp <;> ring
    have hF_shift : ∀ (x v : n → ℝ) (r : ℝ),
        A *ᵥ v = 0 → B *ᵥ v = 0 → F (x + r • v) = F x + r • linearPart a b v := by
      intro x v r hAv hBv
      have hvA : v ⬝ᵥ A *ᵥ v = 0 := by rw [hAv, dotProduct_zero]
      have hvB : v ⬝ᵥ B *ᵥ v = 0 := by rw [hBv, dotProduct_zero]
      have hxvA : x ⬝ᵥ A *ᵥ v = 0 := by rw [hAv, dotProduct_zero]
      have hxvB : x ⬝ᵥ B *ᵥ v = 0 := by rw [hBv, dotProduct_zero]
      ext
      · change quadFun A a p₀ (x + r • v) = quadFun A a p₀ x + r * (a ⬝ᵥ v)
        simp only [quadFun_apply, quad_add hA, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, dotProduct_add, smul_eq_mul, hxvA, hvA]
        ring
      · change quadFun B b q₀ (x + r • v) = quadFun B b q₀ x + r * (b ⬝ᵥ v)
        simp only [quadFun_apply, quad_add hB, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, dotProduct_add, smul_eq_mul, hxvB, hvB]
        ring
    by_cases hA1 : ∃ v : n → ℝ, A *ᵥ v = 0 ∧ B *ᵥ v = 0 ∧ linearPart a b v ≠ 0
    · obtain ⟨v, hAv, hBv, huv⟩ := hA1
      let u : ℝ × ℝ := linearPart a b v
      let det_ud : ℝ := u.1 * d.2 - u.2 * d.1
      by_cases hdet0 : det_ud = 0
      · let c : ℝ := (u.1 * d.1 + u.2 * d.2) / (d.1 ^ 2 + d.2 ^ 2)
        have hu_eq : u = c • d := by
          ext
          · dsimp [c]
            field_simp [hnd.ne']
            dsimp [det_ud] at hdet0
            linear_combination d.2 * hdet0
          · dsimp [c]
            field_simp [hnd.ne']
            dsimp [det_ud] at hdet0
            linear_combination -d.1 * hdet0
        have hc_ne : c ≠ 0 := by
          intro hc0
          apply huv
          change u = 0
          rw [hu_eq, hc0, zero_smul]
        refine ⟨x₁ + (t / c) • v, ?_⟩
        change F (x₁ + (t / c) • v) = s • F x₁ + t • F x₂
        rw [hF_shift x₁ v (t / c) hAv hBv, hy_target]
        change F x₁ + (t / c) • u = F x₁ + t • d
        rw [hu_eq, smul_smul, div_mul_cancel₀ _ hc_ne]
      · let x_lin : ℝ → (n → ℝ) := fun r ↦ (1 - r) • x₁ + r • x₂
        let φ_perp : ℝ × ℝ → ℝ := fun w ↦ (w.1 - (F x₁).1) * d.2 - (w.2 - (F x₁).2) * d.1
        let φ_par : ℝ × ℝ → ℝ := fun w ↦ (w.1 - (F x₁).1) * d.1 + (w.2 - (F x₁).2) * d.2
        let γ : ℝ → (n → ℝ) := fun r ↦ x_lin r + (-φ_perp (F (x_lin r)) / det_ud) • v
        have hγ_perp : ∀ r : ℝ, φ_perp (F (γ r)) = 0 := fun r ↦ by
          dsimp [γ]
          rw [hF_shift (x_lin r) v _ hAv hBv]
          dsimp [φ_perp, u]
          have hdet0' : det_ud ≠ 0 := hdet0
          field_simp [hdet0']
          dsimp [det_ud, u]
          ring
        have hF_cont : Continuous F :=
          (continuous_quadFun A a p₀).prodMk (continuous_quadFun B b q₀)
        have hx_lin_cont : Continuous x_lin := by dsimp [x_lin]; fun_prop
        have hγ_cont : Continuous γ := by
          dsimp [γ, φ_perp]
          fun_prop
        have hγ0 : γ 0 = x₁ := by
          have hx0 : x_lin 0 = x₁ := by simp [x_lin]
          simp [γ, hx0, φ_perp]
        have hγ1 : γ 1 = x₂ := by
          have hx1 : x_lin 1 = x₂ := by simp [x_lin]
          have hp1 : φ_perp (F (x_lin 1)) = 0 := by
            rw [hx1]
            dsimp [φ_perp, d]
            ring
          dsimp [γ]
          rw [hp1]
          simp [hx1]
        have hpar0 : φ_par (F (γ 0)) = 0 := by simp [hγ0, φ_par]
        have hpar1 : φ_par (F (γ 1)) = d.1 ^ 2 + d.2 ^ 2 := by
          rw [hγ1]
          dsimp [φ_par, d]
          ring
        have hcomp : ContinuousOn (φ_par ∘ F ∘ γ) (Set.Icc 0 1) := by
          have hc : Continuous (φ_par ∘ F ∘ γ) := by
            dsimp [Function.comp, φ_par]
            fun_prop
          exact hc.continuousOn
        have ht_between : φ_par (F (γ 0)) ≤ t * (d.1 ^ 2 + d.2 ^ 2) ∧
            t * (d.1 ^ 2 + d.2 ^ 2) ≤ φ_par (F (γ 1)) := by
          rw [hpar0, hpar1]
          exact ⟨mul_nonneg ht_pos.le hnd.le,
            mul_le_of_le_one_left hnd.le ht_lt_one.le⟩
        obtain ⟨r, _, hr⟩ := exists_eq_on_Icc_of_continuous zero_le_one hcomp
          (Or.inl ht_between)
        have hp_r := hγ_perp r
        have hpar_r : φ_par (F (γ r)) = t * (d.1 ^ 2 + d.2 ^ 2) := hr
        refine ⟨γ r, ?_⟩
        change F (γ r) = s • F x₁ + t • F x₂
        rw [hy_target]
        ext
        · have hid : ((F (γ r)).1 - ((F x₁).1 + t * d.1)) * (d.1 ^ 2 + d.2 ^ 2) =
              φ_par (F (γ r)) * d.1 + φ_perp (F (γ r)) * d.2 - t * (d.1 ^ 2 + d.2 ^ 2) * d.1 := by
            dsimp [φ_par, φ_perp]; ring
          rw [hp_r, hpar_r] at hid
          have h0 : ((F (γ r)).1 - ((F x₁).1 + t * d.1)) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by
            linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnd.ne')
        · have hid : ((F (γ r)).2 - ((F x₁).2 + t * d.2)) * (d.1 ^ 2 + d.2 ^ 2) =
              φ_par (F (γ r)) * d.2 - φ_perp (F (γ r)) * d.1 - t * (d.1 ^ 2 + d.2 ^ 2) * d.2 := by
            dsimp [φ_par, φ_perp]; ring
          rw [hp_r, hpar_r] at hid
          have h0 : ((F (γ r)).2 - ((F x₁).2 + t * d.2)) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by
            linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnd.ne')
    · push Not at hA1
      have hcol_aux : ∀ (d' : ℝ × ℝ), d' ≠ 0 → d'.1 • B = d'.2 • A →
          ∃ (Q : Matrix n n ℝ) (β x_c : n → ℝ) (k : ℝ × ℝ),
            Q.IsSymm ∧
            (∀ x : n → ℝ, homogPart A B x = (x ⬝ᵥ Q *ᵥ x) • d') ∧
            (∀ x : n → ℝ, d'.1 * (b ⬝ᵥ x) = d'.2 * (a ⬝ᵥ x) ↔ β ⬝ᵥ x = 0) ∧
            (∀ z : n → ℝ, F (z - x_c) = (z ⬝ᵥ Q *ᵥ z) • d' + (β ⬝ᵥ z) • (-d'.2, d'.1) + k) := by
        intro d' hd' hcol'
        obtain ⟨Q, β, x_c, k, hQ, _, _, hhomog, _, hβ_iff, hform⟩ :=
          colinear_complete_square hA hB p₀ q₀ hd' hcol' hA1
        exact ⟨Q, β, x_c, k, hQ, hhomog, hβ_iff, hform⟩
      by_cases hA2 : d.1 • B = d.2 • A
      · obtain ⟨Q, β, x_c, k, hQ, _, _, hform⟩ := hcol_aux d hd hA2
        let z₁ : n → ℝ := x₁ + x_c
        let z₂ : n → ℝ := x₂ + x_c
        have hz₁_sub : z₁ - x_c = x₁ := add_sub_cancel_right x₁ x_c
        have hz₂_sub : z₂ - x_c = x₂ := add_sub_cancel_right x₂ x_c
        have hdiff : (z₂ ⬝ᵥ Q *ᵥ z₂ - z₁ ⬝ᵥ Q *ᵥ z₁) • d +
            (β ⬝ᵥ z₂ - β ⬝ᵥ z₁) • (-d.2, d.1) = (1 : ℝ) • d + (0 : ℝ) • (-d.2, d.1) := by
          have h1 := hform z₁
          have h2 := hform z₂
          rw [hz₁_sub] at h1
          rw [hz₂_sub] at h2
          have hsub : F x₂ - F x₁ = d := rfl
          rw [h2, h1] at hsub
          ext <;>
            · have := congrArg Prod.fst hsub
              have := congrArg Prod.snd hsub
              simp at *; linarith
        obtain ⟨hq_diff, hβ_diff⟩ := orthog_basis_inj hd hdiff
        let ψ_q : ℝ → ℝ := fun r ↦ ((1 - r) • z₁ + r • z₂) ⬝ᵥ Q *ᵥ ((1 - r) • z₁ + r • z₂)
        have hψ_cont : ContinuousOn ψ_q (Set.Icc 0 1) := by
          have hc : Continuous (fun r : ℝ ↦ quadFun Q 0 0 ((1 - r) • z₁ + r • z₂)) :=
            (continuous_quadFun Q 0 0).comp (by fun_prop)
          simpa [ψ_q] using hc.continuousOn
        have hψ0 : ψ_q 0 = z₁ ⬝ᵥ Q *ᵥ z₁ := by simp [ψ_q]
        have hψ1 : ψ_q 1 = z₁ ⬝ᵥ Q *ᵥ z₁ + 1 := by simp [ψ_q]; linarith
        obtain ⟨r, _, hr⟩ := exists_eq_on_Icc_of_continuous (y := z₁ ⬝ᵥ Q *ᵥ z₁ + t)
          zero_le_one hψ_cont (Or.inl ⟨by rw [hψ0]; linarith, by rw [hψ1]; linarith⟩)
        let zr : n → ℝ := (1 - r) • z₁ + r • z₂
        have hβ_zr : β ⬝ᵥ zr = β ⬝ᵥ z₁ := by
          dsimp [zr]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          linear_combination r * hβ_diff
        refine ⟨zr - x_c, ?_⟩
        change F (zr - x_c) = s • F x₁ + t • F x₂
        dsimp [ψ_q] at hr
        rw [hy_target, hform zr, hr, hβ_zr]
        have hFz₁ := hform z₁
        rw [hz₁_sub] at hFz₁
        rw [hFz₁]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      · let y : ℝ × ℝ := F x₁ + t • d
        let M_perp : Matrix n n ℝ := d.1 • B - d.2 • A
        let M_par : Matrix n n ℝ := d.1 • A + d.2 • B
        let l_perp : n → ℝ := d.1 • b - d.2 • a
        let l_par : n → ℝ := d.1 • a + d.2 • b
        let c_perp : ℝ := d.1 * (q₀ - y.2) - d.2 * (p₀ - y.1)
        let c_par : ℝ := d.1 * (p₀ - y.1) + d.2 * (q₀ - y.2)
        have hM_perp_symm : M_perp.IsSymm := (hB.smul d.1).sub (hA.smul d.2)
        have hM_par_symm : M_par.IsSymm := (hA.smul d.1).add (hB.smul d.2)
        have hM_perp_ne : M_perp ≠ 0 := sub_ne_zero.mpr hA2
        have hperp_eval : ∀ x : n → ℝ,
            quadFun M_perp l_perp c_perp x =
              d.1 * ((F x).2 - y.2) - d.2 * ((F x).1 - y.1) := fun x ↦ by
          simp only [quadFun_apply, M_perp, l_perp, c_perp, F, Matrix.sub_mulVec,
            Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct,
            smul_eq_mul]
          ring
        have hpar_eval : ∀ x : n → ℝ,
            quadFun M_par l_par c_par x =
              d.1 * ((F x).1 - y.1) + d.2 * ((F x).2 - y.2) := fun x ↦ by
          simp only [quadFun_apply, M_par, l_par, c_par, F, Matrix.add_mulVec,
            Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
            smul_eq_mul]
          ring
        have hperp1 : quadFun M_perp l_perp c_perp x₁ = 0 := by
          rw [hperp_eval]; dsimp [y, d]; ring
        have hperp2 : quadFun M_perp l_perp c_perp x₂ = 0 := by
          rw [hperp_eval]; dsimp [y, d]; ring
        have hpar1 : quadFun M_par l_par c_par x₁ < 0 := by
          rw [hpar_eval]
          have hid : d.1 * ((F x₁).1 - y.1) + d.2 * ((F x₁).2 - y.2) =
              -t * (d.1 ^ 2 + d.2 ^ 2) := by dsimp [y, d]; ring
          rw [hid]
          nlinarith
        have hpar2 : 0 < quadFun M_par l_par c_par x₂ := by
          rw [hpar_eval]
          have hid : d.1 * ((F x₂).1 - y.1) + d.2 * ((F x₂).2 - y.2) =
              (1 - t) * (d.1 ^ 2 + d.2 ^ 2) := by dsimp [y, d]; ring
          rw [hid]
          nlinarith
        by_cases hindep : ∀ α : ℝ, M_par ≠ α • M_perp
        · obtain ⟨x₀, h0_perp, h0_par⟩ := exists_zero_on_quad_zero_locus hM_perp_symm hM_par_symm
            hM_perp_ne hindep hperp1 hperp2 hpar1 hpar2
          rw [hperp_eval] at h0_perp
          rw [hpar_eval] at h0_par
          refine ⟨x₀, ?_⟩
          change F x₀ = s • F x₁ + t • F x₂
          rw [hy_target]
          change F x₀ = y
          ext
          · have hid : ((F x₀).1 - y.1) * (d.1 ^ 2 + d.2 ^ 2) =
                (d.1 * ((F x₀).1 - y.1) + d.2 * ((F x₀).2 - y.2)) * d.1 -
                  (d.1 * ((F x₀).2 - y.2) - d.2 * ((F x₀).1 - y.1)) * d.2 := by ring
            rw [h0_par, h0_perp] at hid
            have h0 : ((F x₀).1 - y.1) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnd.ne')
          · have hid : ((F x₀).2 - y.2) * (d.1 ^ 2 + d.2 ^ 2) =
                (d.1 * ((F x₀).1 - y.1) + d.2 * ((F x₀).2 - y.2)) * d.2 +
                  (d.1 * ((F x₀).2 - y.2) - d.2 * ((F x₀).1 - y.1)) * d.1 := by ring
            rw [h0_par, h0_perp] at hid
            have h0 : ((F x₀).2 - y.2) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnd.ne')
        · push Not at hindep
          obtain ⟨α, hα⟩ := hindep
          let d' : ℝ × ℝ := (-α * d.1 + d.2, -α * d.2 - d.1)
          have hd' : d' ≠ 0 := by
            intro hd0
            have h1 : -α * d.1 + d.2 = 0 := congrArg Prod.fst hd0
            have h2 : -α * d.2 - d.1 = 0 := congrArg Prod.snd hd0
            have hsum : (α ^ 2 + 1) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by
              calc (α ^ 2 + 1) * (d.1 ^ 2 + d.2 ^ 2)
                  = (-α * d.1 + d.2) * (-α * d.1 + d.2) +
                      (-α * d.2 - d.1) * (-α * d.2 - d.1) := by ring
                _ = 0 := by rw [h1, h2]; ring
            have hpos : 0 < (α ^ 2 + 1) * (d.1 ^ 2 + d.2 ^ 2) := by positivity
            linarith
          have hcol' : d'.1 • B = d'.2 • A := by
            have hsub0 : d'.1 • B - d'.2 • A = 0 := by
              calc d'.1 • B - d'.2 • A
                  = M_par - α • M_perp := by
                      dsimp [d', M_par, M_perp]
                      ext i j; simp; ring
                _ = 0 := by rw [hα, sub_self]
            exact sub_eq_zero.mp hsub0
          obtain ⟨Q', β', x_c', k', hQ', hhomog', hβ_iff', hform'⟩ := hcol_aux d' hd' hcol'
          let z₁ : n → ℝ := x₁ + x_c'
          let z₂ : n → ℝ := x₂ + x_c'
          let zt : n → ℝ := (1 - t) • z₁ + t • z₂
          have hz₁_sub : z₁ - x_c' = x₁ := add_sub_cancel_right x₁ x_c'
          have hz₂_sub : z₂ - x_c' = x₂ := add_sub_cancel_right x₂ x_c'
          let target_q : ℝ := (1 - t) * (z₁ ⬝ᵥ Q' *ᵥ z₁) + t * (z₂ ⬝ᵥ Q' *ᵥ z₂)
          have hβ_zt : β' ⬝ᵥ zt = (1 - t) * (β' ⬝ᵥ z₁) + t * (β' ⬝ᵥ z₂) := by
            dsimp [zt]
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hzt_base : target_q • d' + (β' ⬝ᵥ zt) • (-d'.2, d'.1) + k' = y := by
            have h1 := hform' z₁
            have h2 := hform' z₂
            rw [hz₁_sub] at h1
            rw [hz₂_sub] at h2
            change s • F x₁ + t • F x₂ = y at hy_target
            rw [← hy_target, hs_eq, h1, h2, hβ_zt]
            dsimp [target_q]
            ext <;> simp <;> ring
          have hconc_id : zt ⬝ᵥ Q' *ᵥ zt - target_q =
              -(t * (1 - t) * ((z₂ - z₁) ⬝ᵥ Q' *ᵥ (z₂ - z₁))) := by
            have hzt_eq : zt = (1 - t) • z₁ + t • z₂ := rfl
            have hsym : z₂ ⬝ᵥ Q' *ᵥ z₁ = z₁ ⬝ᵥ Q' *ᵥ z₂ :=
              dotProduct_mulVec_comm_of_isSymm hQ' z₂ z₁
            dsimp [target_q]
            rw [hzt_eq, quad_add hQ', quad_sub hQ']
            simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
            ring
          rcases lt_trichotomy (zt ⬝ᵥ Q' *ᵥ zt) target_q with hlt_q | heq_q | hgt_q
          · have hpos_Q' : ∃ v : n → ℝ, 0 < v ⬝ᵥ Q' *ᵥ v := by
              by_contra! hnonpos
              have hnn : 0 ≤ t * (1 - t) * (-((z₂ - z₁) ⬝ᵥ Q' *ᵥ (z₂ - z₁))) :=
                mul_nonneg (mul_nonneg ht_pos.le (by linarith)) (by linarith [hnonpos (z₂ - z₁)])
              linarith
            obtain ⟨v, hv⟩ := hpos_Q'
            let v' : n → ℝ := (1 / Real.sqrt (v ⬝ᵥ Q' *ᵥ v)) • v
            have hv'_q : v' ⬝ᵥ Q' *ᵥ v' = 1 := by
              dsimp [v']
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
              have hsq : Real.sqrt (v ⬝ᵥ Q' *ᵥ v) ^ 2 = v ⬝ᵥ Q' *ᵥ v := Real.sq_sqrt hv.le
              field_simp [hv.ne']
              exact hsq.symm
            have hA3_neg : ¬ (-(-d') ∉ Set.range (homogPart A B)) := by
              rw [neg_neg]
              refine not_not.mpr ⟨v', ?_⟩
              rw [hhomog' v', hv'_q, one_smul]
            have hcol_neg : (-d').1 • B = (-d').2 • A := by
              simp [hcol']
            have hA2_neg : ¬ ((-d').1 • B ≠ (-d').2 • A) := not_not.mpr hcol_neg
            rcases hrhs (-d') (neg_ne_zero.mpr hd') with h1 | h2 | h3 | ⟨w, hw_h, hw_lin⟩
            · obtain ⟨x, hxA, hxB, hxL⟩ := h1
              exact (hxL (hA1 x hxA hxB)).elim
            · exact (hA2_neg h2).elim
            · exact (hA3_neg h3).elim
            · have hw_q : w ⬝ᵥ Q' *ᵥ w = 1 := by
                have h1 : (w ⬝ᵥ Q' *ᵥ w) • d' + (0 : ℝ) • (-d'.2, d'.1) =
                    (1 : ℝ) • d' + (0 : ℝ) • (-d'.2, d'.1) := by
                  simp only [zero_smul, add_zero]
                  rw [← hhomog' w, hw_h, neg_neg, one_smul]
                exact (orthog_basis_inj hd' h1).1
              have hw_β : β' ⬝ᵥ w = 0 := by
                refine (hβ_iff' w).mp ?_
                have h1 : (-d').1 * (b ⬝ᵥ w) = (-d').2 * (a ⬝ᵥ w) := hw_lin
                simp only [Prod.fst_neg, Prod.snd_neg, neg_mul] at h1
                linarith
              obtain ⟨s_star, hs_star⟩ := quad_line_exists_of_pos hQ' hw_q hlt_q
              refine ⟨(zt + s_star • w) - x_c', ?_⟩
              change F ((zt + s_star • w) - x_c') = s • F x₁ + t • F x₂
              rw [hy_target, hform' (zt + s_star • w)]
              have hβ_sum : β' ⬝ᵥ (zt + s_star • w) = β' ⬝ᵥ zt := by
                rw [dotProduct_add, dotProduct_smul, hw_β, smul_zero, add_zero]
              rw [hs_star, hβ_sum]
              exact hzt_base
          · refine ⟨zt - x_c', ?_⟩
            change F (zt - x_c') = s • F x₁ + t • F x₂
            rw [hy_target, hform' zt, heq_q]
            exact hzt_base
          · have hneg_Q' : ∃ v : n → ℝ, v ⬝ᵥ Q' *ᵥ v < 0 := by
              by_contra! hnonneg
              have hnn : 0 ≤ t * (1 - t) * ((z₂ - z₁) ⬝ᵥ Q' *ᵥ (z₂ - z₁)) :=
                mul_nonneg (mul_nonneg ht_pos.le (by linarith)) (hnonneg (z₂ - z₁))
              linarith
            obtain ⟨v, hv⟩ := hneg_Q'
            let v' : n → ℝ := (1 / Real.sqrt (-(v ⬝ᵥ Q' *ᵥ v))) • v
            have hv'_q : v' ⬝ᵥ Q' *ᵥ v' = -1 := by
              dsimp [v']
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
              have hpos : 0 < -(v ⬝ᵥ Q' *ᵥ v) := by linarith
              have hsq : Real.sqrt (-(v ⬝ᵥ Q' *ᵥ v)) ^ 2 = -(v ⬝ᵥ Q' *ᵥ v) :=
                Real.sq_sqrt hpos.le
              field_simp [hpos.ne']
              rw [hsq]
              ring
            have hA3_pos : ¬ (-d' ∉ Set.range (homogPart A B)) := by
              refine not_not.mpr ⟨v', ?_⟩
              rw [hhomog' v', hv'_q, neg_one_smul]
            have hA2_pos : ¬ (d'.1 • B ≠ d'.2 • A) := not_not.mpr hcol'
            rcases hrhs d' hd' with h1 | h2 | h3 | ⟨w, hw_h, hw_lin⟩
            · obtain ⟨x, hxA, hxB, hxL⟩ := h1
              exact (hxL (hA1 x hxA hxB)).elim
            · exact (hA2_pos h2).elim
            · exact (hA3_pos h3).elim
            · have hw_q : w ⬝ᵥ Q' *ᵥ w = -1 := by
                have h1 : (w ⬝ᵥ Q' *ᵥ w) • d' + (0 : ℝ) • (-d'.2, d'.1) =
                    (-1 : ℝ) • d' + (0 : ℝ) • (-d'.2, d'.1) := by
                  simp only [zero_smul, add_zero]
                  rw [← hhomog' w, hw_h, neg_one_smul]
                exact (orthog_basis_inj hd' h1).1
              have hw_β : β' ⬝ᵥ w = 0 := (hβ_iff' w).mp hw_lin
              obtain ⟨s_star, hs_star⟩ := quad_line_exists_of_neg hQ' hw_q hgt_q
              refine ⟨(zt + s_star • w) - x_c', ?_⟩
              change F ((zt + s_star • w) - x_c') = s • F x₁ + t • F x₂
              rw [hy_target, hform' (zt + s_star • w)]
              have hβ_sum : β' ⬝ᵥ (zt + s_star • w) = β' ⬝ᵥ zt := by
                rw [dotProduct_add, dotProduct_smul, hw_β, smul_zero, add_zero]
              rw [hs_star, hβ_sum]
              exact hzt_base

/-- **Dines's theorem deduced from `jointRange_convex_iff`**: when `a = 0`, `b = 0`, `p₀ = 0`,
and `q₀ = 0`, every nonzero direction `d : ℝ × ℝ` trivially satisfies either `-d ∉ Set.range
(homogPart A B)` or `homogPart A B x = -d` with `d.1 * (0 ⬝ᵥ x) = d.2 * (0 ⬝ᵥ x)`, yielding
convexity of the joint range of two homogeneous quadratic forms. -/
theorem dines_of_jointRange_convex_iff {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ (jointRange (quadFun A 0 0) (quadFun B 0 0)) := by
  rw [jointRange_convex_iff hA hB 0 0 0 0]
  intro d _
  by_cases hA3 : -d ∉ Set.range (homogPart A B)
  · exact Or.inr (Or.inr (Or.inl hA3))
  · push Not at hA3
    obtain ⟨x, hx⟩ := hA3
    exact Or.inr (Or.inr (Or.inr ⟨x, hx, by simp⟩))

end Papers.arxiv_2109_03001

end
