module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07560.PrelimGraph

/-!
# Degree-Based Upper Bounds on the Least Gain Laplacian Eigenvalue

Formalizes the degree-based upper bounds for `λ₁(Φ)` in Section 4 (`\label{sec:least-eig-bounds}`,
`lines 516–674`) of M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada, *Bounds for the
extremal eigenvalues of gain Laplacian matrices* (`arXiv:2102.07560`). All results hold under
standard Lean axioms inside `namespace Papers.«arxiv-2102.07560»`.

## Main declarations

- **Theorem 4.8 (`\label{theorem:d_s+d_t-bound}`) & Remark 4.2**:
  `twoVertexTestVec`, `twoVertexTestVec_def`, `twoVertexTestVec_apply_left`,
  `twoVertexTestVec_apply_right`, `twoVertexTestVec_apply_of_ne`,
  `sum_norm_sq_twoVertexTestVec`, `re_dotProduct_star_lapMatrix_mulVec_twoVertexTestVec`,
  `minLapEigenvalue_le_twoVertex_rayleigh`,
  `minLapEigenvalue_le_inf'_adjPairs_degree_add_sub_two`,
  `minLapEigenvalue_le_inf'_adjPairs_degree_sqrt`, `twoVertex_rayleigh_optimal`,
  `twoVertex_rayleigh_ge_sqrt_of_sq_add_sq_eq_one`,
  `minLapEigenvalue_le_minDegree_sqrt_lt_minDegree`.
- **Theorem 4.9 (`\label{theorem:d_s+d_t+d_i-bound}`)**:
  `triangleTriples`, `triangleTriples_def`, `mem_triangleTriples`, `triangleCosGain`,
  `triangleCosGain_def`, `triangleCosGain_of_adj`, `triangleCosGain_eq_zero_of_not_adj`,
  `abs_triangleCosGain_le_one`, `threeVertexTestVec`, `threeVertexTestVec_def`,
  `threeVertexTestVec_apply_fst`, `threeVertexTestVec_apply_snd`, `threeVertexTestVec_apply_thd`,
  `threeVertexTestVec_apply_of_ne`, `sum_norm_sq_threeVertexTestVec`,
  `re_dotProduct_star_lapMatrix_mulVec_threeVertexTestVec`,
  `minLapEigenvalue_le_triangle_rayleigh`, `minLapEigenvalue_le_inf'_triangle_avg`,
  `minLapEigenvalue_le_inf'_triangle_ab`, `minLapEigenvalue_le_inf'_triangle_ac`,
  `minLapEigenvalue_le_inf'_triangle_bc`.
- **Remark 4.3 (`\label{eq:3d-degree-bound1-tree}`..`4-tree`, `lines 643–673`)**:
  `wedgeTriples`, `wedgeTriples_def`, `mem_wedgeTriples`, `minLapEigenvalue_le_wedge_rayleigh`,
  `minLapEigenvalue_le_inf'_wedge_avg`, `minLapEigenvalue_le_inf'_wedge_ab`,
  `minLapEigenvalue_le_inf'_wedge_ac`, `minLapEigenvalue_le_inf'_wedge_bc`.

## Source correspondence

`Extremal-eig-lap-03-05.tex` (`lines 516–674`):
- Theorem 4.8 (`\label{theorem:d_s+d_t-bound}`, `lines 518–529`) & Remark 4.2 (`lines 554–556`):
  `minLapEigenvalue_le_inf'_adjPairs_*`, `twoVertex_rayleigh_optimal`,
  `minLapEigenvalue_le_minDegree_sqrt_lt_minDegree`.
- Theorem 4.9 (`\label{theorem:d_s+d_t+d_i-bound}`, `lines 560–581`):
  `minLapEigenvalue_le_triangle_rayleigh`, `minLapEigenvalue_le_inf'_triangle_*`.
- Remark 4.3 (`lines 643–673`): `minLapEigenvalue_le_wedge_rayleigh`,
  `minLapEigenvalue_le_inf'_wedge_*`.

## Formalization notes

- In Theorem 4.9(iv) (`\label{theorem:d_s+d_t+d_i-bound}`, `\label{eq:3d-degree-bound4-triangle}`,
  `lines 577` and `634`), the square inside the square root is printed as
  `(2 d_s - d_t - d_r - 2 \cos \theta_{str})^2 + 32`, whereas negating
  `α = d_t + d_r - 2 d_s - 2 \cos \theta_{str}` from `line 629` gives
  `(2 d_s - d_t - d_r + 2 \cos \theta_{str})^2 + 32`. `minLapEigenvalue_le_inf'_triangle_bc`
  formalizes the repaired bound with `+ 2 * triangleCosGain φ t`.
-/

public section

namespace Papers.arxiv_2102_07560

open scoped Matrix
open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Algebraic 1D Quadratic Optimization Helpers -/

section QuadOpt

private lemma quad_opt_unit_circle (α β : ℝ) (hβ : 0 ≤ β) :
    (∃ a : ℝ, a ^ 2 ≤ 1 ∧ α * a ^ 2 - 2 * β * a * Real.sqrt (1 - a ^ 2) =
        (α - Real.sqrt (α ^ 2 + 4 * β ^ 2)) / 2) ∧
      (∀ a : ℝ, a ^ 2 ≤ 1 → (α - Real.sqrt (α ^ 2 + 4 * β ^ 2)) / 2 ≤
        α * a ^ 2 - 2 * β * a * Real.sqrt (1 - a ^ 2)) := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · set r : ℝ := Real.sqrt (α ^ 2 + 4 * β ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = α ^ 2 + 4 * β ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hr0 : r = 0
    · have h0 : α ^ 2 + 4 * β ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      exact ⟨0, by norm_num, by simp [hα0, hβ0, hr0]⟩
    · have hr_pos : 0 < r := hr_nn.lt_of_ne' hr0
      have hα_abs := abs_le_of_sq_le_sq' (by linarith [sq_nonneg β] : α ^ 2 ≤ r ^ 2) hr_nn
      have ha_nn : 0 ≤ (1 - α / r) / 2 := by
        have := (div_le_one hr_pos).mpr hα_abs.2; linarith
      have hneg1 : -1 ≤ α / r := (le_div_iff₀ hr_pos).mpr (by linarith [hα_abs.1])
      let a : ℝ := Real.sqrt ((1 - α / r) / 2)
      have ha_sq : a ^ 2 = (1 - α / r) / 2 := Real.sq_sqrt ha_nn
      have hprod : a * Real.sqrt (1 - a ^ 2) = β / r := by
        dsimp only [a]; rw [show 1 - a ^ 2 = (1 + α / r) / 2 by linarith, ← Real.sqrt_mul ha_nn]
        rw [show (1 - α / r) / 2 * ((1 + α / r) / 2) = (β / r) ^ 2 by
            field_simp; linarith [hr_sq], Real.sqrt_sq (div_nonneg hβ hr_nn)]
      refine ⟨a, by linarith, ?_⟩
      rw [mul_assoc, hprod, ha_sq]; field_simp; linarith [hr_sq]
  · let s : ℝ := Real.sqrt (1 - a ^ 2)
    have hcirc : (a ^ 2 - 1 / 2) ^ 2 + (a * s) ^ 2 = 1 / 4 := by
      linear_combination a ^ 2 * Real.sq_sqrt (by linarith : 0 ≤ 1 - a ^ 2)
    let x : ℝ := α * (a ^ 2 - 1 / 2) - 2 * β * (a * s)
    let y : ℝ := α * (a * s) + 2 * β * (a ^ 2 - 1 / 2)
    have hxy : x ^ 2 + y ^ 2 = (α ^ 2 + 4 * β ^ 2) / 4 := by
      linear_combination (α ^ 2 + 4 * β ^ 2) * hcirc
    have hx_ge := (abs_le_of_sq_le_sq' (by
      nlinarith [sq_nonneg y, Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + 4 * β ^ 2)] :
      x ^ 2 ≤ (Real.sqrt (α ^ 2 + 4 * β ^ 2) / 2) ^ 2) (by positivity)).1
    dsimp only [x, s] at hx_ge; linarith

private lemma quad_opt_two_sq (α β : ℝ) (hβ : 0 ≤ β) :
    (∃ a : ℝ, 2 * a ^ 2 ≤ 1 ∧ α * a ^ 2 - 2 * β * a * Real.sqrt (1 - 2 * a ^ 2) =
        (α - Real.sqrt (α ^ 2 + 8 * β ^ 2)) / 4) ∧
      (∀ a : ℝ, 2 * a ^ 2 ≤ 1 → (α - Real.sqrt (α ^ 2 + 8 * β ^ 2)) / 4 ≤
        α * a ^ 2 - 2 * β * a * Real.sqrt (1 - 2 * a ^ 2)) := by
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨⟨u₀, hu₀_le, hu₀_eq⟩, hu_min⟩ :=
    quad_opt_unit_circle (α / 2) (β / s2) (div_nonneg hβ hs2_pos.le)
  have hsqrt_eq : Real.sqrt ((α / 2) ^ 2 + 4 * (β / s2) ^ 2) =
      Real.sqrt (α ^ 2 + 8 * β ^ 2) / 2 := by
    rw [show (α / 2) ^ 2 + 4 * (β / s2) ^ 2 = (α ^ 2 + 8 * β ^ 2) / 4 by
        rw [div_pow, div_pow, hs2_sq]; ring,
      Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrewrite : ∀ a : ℝ, α * a ^ 2 - 2 * β * a * Real.sqrt (1 - 2 * a ^ 2) =
      (α / 2) * (s2 * a) ^ 2 - 2 * (β / s2) * (s2 * a) * Real.sqrt (1 - (s2 * a) ^ 2) := by
    intro a
    rw [show (s2 * a) ^ 2 = 2 * a ^ 2 by rw [mul_pow, hs2_sq],
      show 2 * (β / s2) * (s2 * a) * Real.sqrt (1 - 2 * a ^ 2) =
        2 * β * a * Real.sqrt (1 - 2 * a ^ 2) by field_simp]; ring
  refine ⟨⟨u₀ / s2, by rw [div_pow, hs2_sq]; linarith, ?_⟩, fun a ha ↦ ?_⟩
  · rw [hrewrite, mul_div_cancel₀ _ hs2_pos.ne', hu₀_eq, hsqrt_eq]; ring
  · have hle := hu_min (s2 * a) (by rw [mul_pow, hs2_sq]; exact ha)
    rw [hsqrt_eq] at hle; rw [hrewrite]; linarith

private lemma quad_opt_two_sq_bound {x α β d₀ : ℝ} (hβ : 0 ≤ β)
    (hx : ∀ a : ℝ, 2 * a ^ 2 ≤ 1 →
      x ≤ α * a ^ 2 - 2 * β * a * Real.sqrt (1 - 2 * a ^ 2) + d₀) :
    x ≤ (α + 4 * d₀ - Real.sqrt (α ^ 2 + 8 * β ^ 2)) / 4 := by
  obtain ⟨⟨a, ha_le, ha_eq⟩, _⟩ := quad_opt_two_sq α β hβ
  have h1 := hx a ha_le; rw [ha_eq] at h1; linarith

end QuadOpt

/-! ### 2. Support-Splitting Quadratic Form Helpers -/

section QuadraticFormHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma re_dotProduct_star_lapMatrix_mulVec_eq_sub [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re = (∑ u : V, (G.degree u : ℝ) * ‖x u‖ ^ 2) -
        ∑ u : V, ∑ v : V, (star (x u) * (φ.adjMatrix u v * x v)).re := by
  rw [dotProduct, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Pi.star_apply, φ.lapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply,
    SimpleGraph.degMatrix_mulVec_apply, mul_sub, Complex.sub_re]
  congr 1
  · have hnorm : star (x u) * x u = ((‖x u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [show star (x u) * ((G.degree u : ℂ) * x u) =
        ((G.degree u : ℝ) : ℂ) * (star (x u) * x u) by push_cast; ring,
      hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]

private lemma minLapEigenvalue_mul_le_re_dotProduct [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    φ.minLapEigenvalue * ∑ v : V, ‖x v‖ ^ 2 ≤ (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re := by
  rw [φ.re_dotProduct_star_lapMatrix_mulVec x]; exact φ.minLapEigenvalue_mul_le_rayleigh x

private lemma sum_eq_add_of_two [Fintype V] {s t : V} (hne : s ≠ t) (f : V → ℝ)
    (hf : ∀ k : V, k ≠ s → k ≠ t → f k = 0) : ∑ k : V, f k = f s + f t := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({s, t} : Finset V)), Finset.sum_pair hne]
  intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hf k hk.1 hk.2

private lemma sum_eq_add_of_three [Fintype V] {s t r : V} (hst : s ≠ t) (hsr : s ≠ r)
    (htr : t ≠ r) (f : V → ℝ) (hf : ∀ k : V, k ≠ s → k ≠ t → k ≠ r → f k = 0) :
    ∑ k : V, f k = f s + f t + f r := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({s, t, r} : Finset V))]
  · rw [Finset.sum_insert (by simp [hst, hsr]), Finset.sum_pair htr]; ring
  · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2.1 hk.2.2

private lemma star_coe_mul_coe (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]

private lemma re_star_mul_adj_pair (z₁ z₂ : Circle) (w : ℂ) (b c : ℝ) :
    (star (star (z₁ : ℂ) * (b : ℂ)) * (w * (star (z₂ : ℂ) * (c : ℂ)))).re =
      b * c * ((z₁ : ℂ) * w * star (z₂ : ℂ)).re := by
  have h : star (star (z₁ : ℂ) * (b : ℂ)) * (w * (star (z₂ : ℂ) * (c : ℂ))) =
      ((b * c : ℝ) : ℂ) * ((z₁ : ℂ) * w * star (z₂ : ℂ)) := by
    rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [h, Complex.re_ofReal_mul]

private lemma re_adj_pair_unit_eq [DecidableRel G.Adj] (φ : G.UnitGain) {s v : V}
    (hsv : G.Adj s v) (a w : ℝ) {x : V → ℂ} (hxs : x s = (a : ℂ))
    (hxv : x v = star ((φ.ofAdj hsv : Circle) : ℂ) * (w : ℂ)) :
    (star (x s) * (φ.adjMatrix s v * x v)).re = a * w ∧
      (star (x v) * (φ.adjMatrix v s * x s)).re = a * w := by
  have hxs' : x s = star ((1 : Circle) : ℂ) * (a : ℂ) := by
    rw [Circle.coe_one, star_one, one_mul, hxs]
  refine ⟨?_, ?_⟩
  · rw [hxs', hxv, φ.adjMatrix_apply_of_adj hsv, re_star_mul_adj_pair, Circle.coe_one, one_mul,
      mul_comm ((φ.ofAdj hsv : Circle) : ℂ), star_coe_mul_coe, Complex.one_re, mul_one]
  · rw [hxv, hxs', φ.adjMatrix_apply_of_adj hsv.symm, re_star_mul_adj_pair, Circle.coe_one,
      star_one, mul_one, φ.coe_ofAdj_symm hsv, mul_comm ((φ.ofAdj hsv : Circle) : ℂ),
      star_coe_mul_coe, Complex.one_re, mul_one, mul_comm w a]

end QuadraticFormHelpers

/-! ### 3. Two-Vertex Degree Bounds -/

section TwoVertexBounds

variable {V : Type*} {G : SimpleGraph V}

/-- Two-vertex real-weighted test vector supported on `s ~ t`:
`x s = a`, `x t = star (φ.ofAdj hst) * b`, and `0` elsewhere. -/
noncomputable def twoVertexTestVec [DecidableEq V] (φ : G.UnitGain) {s t : V} (hst : G.Adj s t)
    (a b : ℝ) (k : V) : ℂ :=
  if k = s then (a : ℂ) else if k = t then star (φ.ofAdj hst : ℂ) * (b : ℂ) else 0

/-- Definitional expansion of `twoVertexTestVec`. -/
theorem twoVertexTestVec_def [DecidableEq V] (φ : G.UnitGain) {s t : V} (hst : G.Adj s t)
    (a b : ℝ) (k : V) : twoVertexTestVec φ hst a b k =
      if k = s then (a : ℂ) else if k = t then star (φ.ofAdj hst : ℂ) * (b : ℂ) else 0 := by rfl

/-- Evaluation of `twoVertexTestVec` at `s`. -/
@[simp, grind =] theorem twoVertexTestVec_apply_left [DecidableEq V] (φ : G.UnitGain)
    {s t : V} (hst : G.Adj s t) (a b : ℝ) : twoVertexTestVec φ hst a b s = (a : ℂ) := by
  simp [twoVertexTestVec_def]

/-- Evaluation of `twoVertexTestVec` at `t`. -/
@[simp, grind =] theorem twoVertexTestVec_apply_right [DecidableEq V] (φ : G.UnitGain)
    {s t : V} (hst : G.Adj s t) (a b : ℝ) :
    twoVertexTestVec φ hst a b t = star (φ.ofAdj hst : ℂ) * (b : ℂ) := by
  simp [twoVertexTestVec_def, hst.ne.symm]

/-- Evaluation of `twoVertexTestVec` away from `{s, t}`. -/
@[simp, grind =] theorem twoVertexTestVec_apply_of_ne [DecidableEq V] (φ : G.UnitGain)
    {s t : V} (hst : G.Adj s t) (a b : ℝ) {k : V} (hks : k ≠ s) (hkt : k ≠ t) :
    twoVertexTestVec φ hst a b k = 0 := by simp [twoVertexTestVec_def, hks, hkt]

/-- Squared Euclidean norm of `twoVertexTestVec`: `∑ k, ‖x k‖^2 = a^2 + b^2`. -/
theorem sum_norm_sq_twoVertexTestVec [Fintype V] [DecidableEq V] (φ : G.UnitGain) {s t : V}
    (hst : G.Adj s t) (a b : ℝ) :
    ∑ k : V, ‖twoVertexTestVec φ hst a b k‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [sum_eq_add_of_two hst.ne (fun k ↦ ‖twoVertexTestVec φ hst a b k‖ ^ 2)
    (fun k hks hkt ↦ by simp [hks, hkt])]
  simp [Complex.norm_real, Circle.norm_coe]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Exact Rayleigh quadratic form of `twoVertexTestVec`: `a^2 d_s + b^2 d_t - 2ab`. -/
theorem re_dotProduct_star_lapMatrix_mulVec_twoVertexTestVec (φ : G.UnitGain) {s t : V}
    (hst : G.Adj s t) (a b : ℝ) :
    (star (twoVertexTestVec φ hst a b) ⬝ᵥ (φ.lapMatrix *ᵥ twoVertexTestVec φ hst a b)).re =
      a ^ 2 * (G.degree s : ℝ) + b ^ 2 * (G.degree t : ℝ) - 2 * a * b := by
  let x := twoVertexTestVec φ hst a b
  have hx0 : ∀ k : V, k ≠ s → k ≠ t → x k = 0 := fun k ↦ twoVertexTestVec_apply_of_ne φ hst a b
  rw [re_dotProduct_star_lapMatrix_mulVec_eq_sub]
  have hdeg : ∑ u : V, (G.degree u : ℝ) * ‖x u‖ ^ 2 =
      a ^ 2 * (G.degree s : ℝ) + b ^ 2 * (G.degree t : ℝ) := by
    rw [sum_eq_add_of_two hst.ne _ (fun k hks hkt ↦ by simp [x, hx0 k hks hkt])]
    simp [x, Complex.norm_real, Circle.norm_coe, mul_comm]
  let g : V → V → ℝ := fun u v ↦ (star (x u) * (φ.adjMatrix u v * x v)).re
  have hinner : ∀ u : V, ∑ v : V, g u v = g u s + g u t := fun u ↦
    sum_eq_add_of_two hst.ne (g u) fun v hvs hvt ↦ by simp [g, x, hx0 v hvs hvt]
  have houter : ∑ u : V, ∑ v : V, g u v = (g s s + g s t) + (g t s + g t t) := by
    simp_rw [hinner]
    exact sum_eq_add_of_two hst.ne _ fun u hus hut ↦ by simp [g, x, hx0 u hus hut]
  have hdiag : ∀ u : V, g u u = 0 := fun u ↦ by simp [g]
  obtain ⟨hg_st, hg_ts⟩ := re_adj_pair_unit_eq φ hst a b
    (twoVertexTestVec_apply_left φ hst a b) (twoVertexTestVec_apply_right φ hst a b)
  dsimp only [g] at hdiag hg_st hg_ts ⊢
  rw [hdeg, houter]; dsimp only [g]; rw [hdiag s, hdiag t, hg_st, hg_ts]; ring

/-- Unit-norm two-vertex Rayleigh bound for `λ₁(Φ)` on an adjacent pair `s ~ t`. -/
theorem minLapEigenvalue_le_twoVertex_rayleigh (φ : G.UnitGain) {s t : V} (hst : G.Adj s t)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    φ.minLapEigenvalue ≤ a ^ 2 * (G.degree s : ℝ) + b ^ 2 * (G.degree t : ℝ) - 2 * a * b := by
  have hray := minLapEigenvalue_mul_le_re_dotProduct φ (twoVertexTestVec φ hst a b)
  rw [sum_norm_sq_twoVertexTestVec, hab, mul_one,
    re_dotProduct_star_lapMatrix_mulVec_twoVertexTestVec] at hray
  exact hray

/-- Edge-degree average upper bound on the least gain Laplacian eigenvalue:
`λ₁(Φ) ≤ min_{s ~ t} (d_s + d_t - 2) / 2`. -/
theorem minLapEigenvalue_le_inf'_adjPairs_degree_add_sub_two (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) :
    φ.minLapEigenvalue ≤ (adjPairs G).inf' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ) - 2) / 2 := by
  refine Finset.le_inf' _ _ fun p hp ↦ ?_
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hle := minLapEigenvalue_le_twoVertex_rayleigh φ ((mem_adjPairs G).mp hp) (by linarith)
  rw [hsq, mul_assoc 2, show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 by rw [← sq, hsq]]
    at hle
  exact hle.trans_eq (by ring)

/-- Optimal two-vertex edge-degree upper bound on the least gain Laplacian eigenvalue:
`λ₁(Φ) ≤ min_{s ~ t} (d_s + d_t - √((d_s - d_t)^2 + 4)) / 2`. -/
theorem minLapEigenvalue_le_inf'_adjPairs_degree_sqrt (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) :
    φ.minLapEigenvalue ≤ (adjPairs G).inf' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ) -
          Real.sqrt (((G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)) ^ 2 + 4)) / 2 := by
  refine Finset.le_inf' _ _ fun p hp ↦ ?_
  let α : ℝ := (G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)
  obtain ⟨⟨a, _, ha_eq⟩, _⟩ := quad_opt_unit_circle α 1 zero_le_one
  let b : ℝ := Real.sqrt (1 - a ^ 2)
  have hb_sq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hle := minLapEigenvalue_le_twoVertex_rayleigh φ ((mem_adjPairs G).mp hp)
    (by linarith : a ^ 2 + b ^ 2 = 1)
  rw [show a ^ 2 * (G.degree p.1 : ℝ) + b ^ 2 * (G.degree p.2 : ℝ) - 2 * a * b =
      (α * a ^ 2 - 2 * 1 * a * Real.sqrt (1 - a ^ 2)) + (G.degree p.2 : ℝ) by
      dsimp only [α, b]; linear_combination (G.degree p.2 : ℝ) * hb_sq, ha_eq] at hle
  exact hle.trans_eq (by dsimp only [α]; ring_nf)

/-- General unit-norm two-vertex Rayleigh lower bound for all `a^2 + b^2 = 1`. -/
theorem twoVertex_rayleigh_ge_sqrt_of_sq_add_sq_eq_one (φ : G.UnitGain) {s t : V}
    (hst : G.Adj s t) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((G.degree s : ℝ) + (G.degree t : ℝ) -
        Real.sqrt (((G.degree s : ℝ) - (G.degree t : ℝ)) ^ 2 + 4)) / 2 ≤
      (star (twoVertexTestVec φ hst a b) ⬝ᵥ (φ.lapMatrix *ᵥ twoVertexTestVec φ hst a b)).re := by
  rw [re_dotProduct_star_lapMatrix_mulVec_twoVertexTestVec]
  let α : ℝ := (G.degree s : ℝ) - (G.degree t : ℝ)
  have hmin := (quad_opt_unit_circle α 1 zero_le_one).2 |a|
    (by simpa [sq_abs] using (by linarith [sq_nonneg b] : a ^ 2 ≤ 1))
  have hb_sq : b ^ 2 = 1 - a ^ 2 := by linarith
  have hle_abs : a * b ≤ |a| * Real.sqrt (1 - a ^ 2) := by
    rw [← show |b| = Real.sqrt (1 - a ^ 2) by rw [← hb_sq, Real.sqrt_sq_eq_abs], ← abs_mul]
    exact le_abs_self (a * b)
  simp only [sq_abs] at hmin
  have hrew : a ^ 2 * (G.degree s : ℝ) + b ^ 2 * (G.degree t : ℝ) =
      α * a ^ 2 + (G.degree t : ℝ) := by
    dsimp only [α]; linear_combination (G.degree t : ℝ) * hb_sq
  dsimp only [α] at hmin; linarith

/-- Optimality of the two-vertex square-root Rayleigh bound over all `a` with `a^2 ≤ 1`
(with `b = √(1 - a^2)`). -/
theorem twoVertex_rayleigh_optimal (φ : G.UnitGain) {s t : V} (hst : G.Adj s t) :
    (∀ a : ℝ, a ^ 2 ≤ 1 →
      ((G.degree s : ℝ) + (G.degree t : ℝ) -
          Real.sqrt (((G.degree s : ℝ) - (G.degree t : ℝ)) ^ 2 + 4)) / 2 ≤
        (star (twoVertexTestVec φ hst a (Real.sqrt (1 - a ^ 2))) ⬝ᵥ
          (φ.lapMatrix *ᵥ twoVertexTestVec φ hst a (Real.sqrt (1 - a ^ 2)))).re) ∧
    (∃ a : ℝ, a ^ 2 ≤ 1 ∧
      (star (twoVertexTestVec φ hst a (Real.sqrt (1 - a ^ 2))) ⬝ᵥ
          (φ.lapMatrix *ᵥ twoVertexTestVec φ hst a (Real.sqrt (1 - a ^ 2)))).re =
        ((G.degree s : ℝ) + (G.degree t : ℝ) -
          Real.sqrt (((G.degree s : ℝ) - (G.degree t : ℝ)) ^ 2 + 4)) / 2) := by
  refine ⟨fun a ha ↦ twoVertex_rayleigh_ge_sqrt_of_sq_add_sq_eq_one φ hst
    (by linear_combination Real.sq_sqrt (by linarith : 0 ≤ 1 - a ^ 2)), ?_⟩
  let α : ℝ := (G.degree s : ℝ) - (G.degree t : ℝ)
  obtain ⟨⟨a₀, ha₀_le, ha₀_eq⟩, _⟩ := quad_opt_unit_circle α 1 zero_le_one
  refine ⟨a₀, ha₀_le, ?_⟩
  rw [re_dotProduct_star_lapMatrix_mulVec_twoVertexTestVec,
    show a₀ ^ 2 * (G.degree s : ℝ) + Real.sqrt (1 - a₀ ^ 2) ^ 2 * (G.degree t : ℝ) -
        2 * a₀ * Real.sqrt (1 - a₀ ^ 2) =
      (α * a₀ ^ 2 - 2 * 1 * a₀ * Real.sqrt (1 - a₀ ^ 2)) + (G.degree t : ℝ) by
      dsimp only [α]
      linear_combination (G.degree t : ℝ) * Real.sq_sqrt (by linarith : 0 ≤ 1 - a₀ ^ 2), ha₀_eq]
  dsimp only [α]; ring_nf

private lemma lt_sqrt_sq_add_four (x : ℝ) : x < Real.sqrt (x ^ 2 + 4) := by
  have hsq : |x| < Real.sqrt (x ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  linarith [le_abs_self x]

private lemma sub_sqrt_sq_add_four_mono {c a b : ℝ} (hab : a ≤ b) :
    a - Real.sqrt ((a - c) ^ 2 + 4) ≤ b - Real.sqrt ((b - c) ^ 2 + 4) := by
  set u : ℝ := b - c; set v : ℝ := a - c
  set su : ℝ := Real.sqrt (u ^ 2 + 4); set sv : ℝ := Real.sqrt (v ^ 2 + 4)
  have hdiff : (u - v) * (u + v) = (su - sv) * (su + sv) := by
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ v ^ 2 + 4) -
      Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + 4)
  have hmul : (su - sv) * (su + sv) ≤ (u - v) * (su + sv) :=
    hdiff ▸ mul_le_mul_of_nonneg_left
      (by linarith [lt_sqrt_sq_add_four u, lt_sqrt_sq_add_four v]) (by dsimp [u, v]; linarith)
  have hsub := le_of_mul_le_mul_right hmul
    (add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  dsimp [u, v, su, sv] at hsub; linarith

/-- For a nonempty finite graph with positive minimum degree
`δ = Finset.univ.inf' Finset.univ_nonempty (fun v ↦ G.degree v) > 0`,
`λ₁(Φ) ≤ (δ + (n - 1) - √((n - 1 - δ)^2 + 4)) / 2 < δ`. -/
theorem minLapEigenvalue_le_minDegree_sqrt_lt_minDegree [Nonempty V] (φ : G.UnitGain) :
    let δ := Finset.univ.inf' Finset.univ_nonempty (fun v ↦ G.degree v)
    0 < δ →
      φ.minLapEigenvalue ≤ ((δ : ℝ) + (Fintype.card V - 1 : ℝ) -
            Real.sqrt (((Fintype.card V - 1 : ℝ) - (δ : ℝ)) ^ 2 + 4)) / 2 ∧
        ((δ : ℝ) + (Fintype.card V - 1 : ℝ) -
            Real.sqrt (((Fintype.card V - 1 : ℝ) - (δ : ℝ)) ^ 2 + 4)) / 2 < (δ : ℝ) := by
  intro δ hδ_pos
  obtain ⟨s, _, hs_deg⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v ↦ G.degree v)
  obtain ⟨t, ht_mem⟩ : (G.neighborFinset s).Nonempty := Finset.card_pos.mp (by
    rw [G.card_neighborFinset_eq_degree, ← hs_deg]; exact hδ_pos)
  have hst : G.Adj s t := (G.mem_neighborFinset s t).mp ht_mem
  have hbound_st := (minLapEigenvalue_le_inf'_adjPairs_degree_sqrt φ
    ⟨s(s, t), (G.mem_edgeFinset).mpr hst⟩).trans (Finset.inf'_le
    (fun p : V × V ↦ ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ) -
      Real.sqrt (((G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)) ^ 2 + 4)) / 2)
    ((mem_adjPairs G (p := (s, t))).mpr hst))
  have hdt_le : (G.degree t : ℝ) ≤ (Fintype.card V - 1 : ℝ) := by
    rw [← show ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 by
      rw [Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]]
    exact Nat.cast_le.mpr (Nat.le_pred_of_lt (G.degree_lt_card_verts t))
  have hmono := sub_sqrt_sq_add_four_mono (c := (δ : ℝ)) hdt_le
  have hsq_symm : ((δ : ℝ) - (G.degree t : ℝ)) ^ 2 = ((G.degree t : ℝ) - (δ : ℝ)) ^ 2 := by ring
  refine ⟨?_, by linarith [lt_sqrt_sq_add_four ((Fintype.card V - 1 : ℝ) - (δ : ℝ))]⟩
  dsimp only at hbound_st; rw [← hs_deg, hsq_symm] at hbound_st; linarith [hbound_st, hmono]

end TwoVertexBounds

/-! ### 4. Three-Vertex Triangle and Induced `P₃` Bounds -/

section ThreeVertexBounds

variable {V : Type*} {G : SimpleGraph V}

/-- Finset of ordered triangle triples `(s, t, r)` in `G`: `s ~ t`, `s ~ r`, and `t ~ r`. -/
def triangleTriples [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V × V) :=
  Finset.univ.filter fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2

/-- Definitional expansion of `triangleTriples`. -/
theorem triangleTriples_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleTriples G =
      Finset.univ.filter fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 := by
  rfl

/-- Membership characterization for `triangleTriples`. -/
@[simp, grind =] theorem mem_triangleTriples [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : V × V × V} :
    t ∈ triangleTriples G ↔ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 := by
  simp [triangleTriples_def]

/-- Finset of ordered induced `P₃` triples `(s, t, r)` centered at `s`:
`s ~ t`, `s ~ r`, `t ≠ r`, and `¬ (t ~ r)`. -/
def wedgeTriples [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V × V) :=
  Finset.univ.filter fun t ↦
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2

/-- Definitional expansion of `wedgeTriples`. -/
theorem wedgeTriples_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    wedgeTriples G = Finset.univ.filter fun t ↦
      G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 := by rfl

/-- Membership characterization for `wedgeTriples`. -/
@[simp, grind =] theorem mem_wedgeTriples [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : V × V × V} : t ∈ wedgeTriples G ↔
      G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 := by
  simp [wedgeTriples_def]

/-- Real part `cos θ_{str} = Re(φ_{st} φ_{tr} φ_{rs})` of the oriented triangle gain of
`t = (s, t', r)` (guarded to `0` when `t` is not a triangle). -/
noncomputable def triangleCosGain [DecidableRel G.Adj] (φ : G.UnitGain) (t : V × V × V) : ℝ :=
  if h : G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 then
    ((φ.ofAdj h.1 : ℂ) * (φ.ofAdj h.2.2 : ℂ) * (φ.ofAdj h.2.1.symm : ℂ)).re
  else 0

/-- Definitional expansion of `triangleCosGain`. -/
theorem triangleCosGain_def [DecidableRel G.Adj] (φ : G.UnitGain) (t : V × V × V) :
    triangleCosGain φ t =
      if h : G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 then
        ((φ.ofAdj h.1 : ℂ) * (φ.ofAdj h.2.2 : ℂ) * (φ.ofAdj h.2.1.symm : ℂ)).re
      else 0 := by rfl

/-- Evaluation of `triangleCosGain` on a triangle `(s, t', r)`. -/
theorem triangleCosGain_of_adj [DecidableRel G.Adj] (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr : G.Adj t r) :
    triangleCosGain φ (s, t, r) =
      ((φ.ofAdj hst : ℂ) * (φ.ofAdj htr : ℂ) * (φ.ofAdj hsr.symm : ℂ)).re := by
  rw [triangleCosGain_def]; simp [hst, hsr, htr]

/-- Evaluation of `triangleCosGain` as `0` when the second and third vertices are not adjacent. -/
theorem triangleCosGain_eq_zero_of_not_adj [DecidableRel G.Adj] (φ : G.UnitGain) {s t r : V}
    (htr : ¬ G.Adj t r) : triangleCosGain φ (s, t, r) = 0 := by
  rw [triangleCosGain_def]; simp [htr]

/-- Boundedness `|cos θ_{str}| ≤ 1` of `triangleCosGain`. -/
theorem abs_triangleCosGain_le_one [DecidableRel G.Adj] (φ : G.UnitGain) (t : V × V × V) :
    |triangleCosGain φ t| ≤ 1 := by
  rw [triangleCosGain_def]
  split_ifs with h
  · have hnorm : ‖(φ.ofAdj h.1 : ℂ) * (φ.ofAdj h.2.2 : ℂ) * (φ.ofAdj h.2.1.symm : ℂ)‖ = 1 := by
      simp [Circle.norm_coe]
    exact (Complex.abs_re_le_norm _).trans_eq hnorm
  · norm_num

private lemma triangleCosGain_add_one_nonneg [DecidableRel G.Adj] (φ : G.UnitGain)
    (t : V × V × V) : 0 ≤ triangleCosGain φ t + 1 := by
  linarith [(abs_le.mp (abs_triangleCosGain_le_one φ t)).1]

/-- Three-vertex real-weighted test vector supported on `{s, t, r}` with `s ~ t` and `s ~ r`:
`x s = a`, `x t = star (φ.ofAdj hst) * b`, `x r = star (φ.ofAdj hsr) * c`, and `0` elsewhere. -/
noncomputable def threeVertexTestVec [DecidableEq V] (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (a b c : ℝ) (k : V) : ℂ :=
  if k = s then (a : ℂ) else if k = t then star (φ.ofAdj hst : ℂ) * (b : ℂ)
  else if k = r then star (φ.ofAdj hsr : ℂ) * (c : ℂ) else 0

/-- Definitional expansion of `threeVertexTestVec`. -/
theorem threeVertexTestVec_def [DecidableEq V] (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (a b c : ℝ) (k : V) :
    threeVertexTestVec φ hst hsr a b c k =
      if k = s then (a : ℂ) else if k = t then star (φ.ofAdj hst : ℂ) * (b : ℂ)
      else if k = r then star (φ.ofAdj hsr : ℂ) * (c : ℂ) else 0 := by rfl

/-- Evaluation of `threeVertexTestVec` at `s`. -/
@[simp, grind =] theorem threeVertexTestVec_apply_fst [DecidableEq V] (φ : G.UnitGain)
    {s t r : V} (hst : G.Adj s t) (hsr : G.Adj s r) (a b c : ℝ) :
    threeVertexTestVec φ hst hsr a b c s = (a : ℂ) := by simp [threeVertexTestVec_def]

/-- Evaluation of `threeVertexTestVec` at `t`. -/
@[simp, grind =] theorem threeVertexTestVec_apply_snd [DecidableEq V] (φ : G.UnitGain)
    {s t r : V} (hst : G.Adj s t) (hsr : G.Adj s r) (a b c : ℝ) :
    threeVertexTestVec φ hst hsr a b c t = star (φ.ofAdj hst : ℂ) * (b : ℂ) := by
  simp [threeVertexTestVec_def, hst.ne.symm]

/-- Evaluation of `threeVertexTestVec` at `r` (when `t ≠ r`). -/
@[simp, grind =] theorem threeVertexTestVec_apply_thd [DecidableEq V] (φ : G.UnitGain)
    {s t r : V} (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) (a b c : ℝ) :
    threeVertexTestVec φ hst hsr a b c r = star (φ.ofAdj hsr : ℂ) * (c : ℂ) := by
  simp [threeVertexTestVec_def, hsr.ne.symm, htr_ne.symm]

/-- Evaluation of `threeVertexTestVec` away from `{s, t, r}`. -/
@[simp, grind =] theorem threeVertexTestVec_apply_of_ne [DecidableEq V] (φ : G.UnitGain)
    {s t r : V} (hst : G.Adj s t) (hsr : G.Adj s r) (a b c : ℝ) {k : V}
    (hks : k ≠ s) (hkt : k ≠ t) (hkr : k ≠ r) :
    threeVertexTestVec φ hst hsr a b c k = 0 := by simp [threeVertexTestVec_def, hks, hkt, hkr]

/-- Squared Euclidean norm of `threeVertexTestVec`: `∑ k, ‖x k‖^2 = a^2 + b^2 + c^2`. -/
theorem sum_norm_sq_threeVertexTestVec [Fintype V] [DecidableEq V] (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) (a b c : ℝ) :
    ∑ k : V, ‖threeVertexTestVec φ hst hsr a b c k‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [sum_eq_add_of_three hst.ne hsr.ne htr_ne
    (fun k ↦ ‖threeVertexTestVec φ hst hsr a b c k‖ ^ 2)
    (fun k hks hkt hkr ↦ by simp [hks, hkt, hkr])]
  simp [htr_ne, Complex.norm_real, Circle.norm_coe]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Exact Rayleigh quadratic form of `threeVertexTestVec` (covering both triangles and induced
`P₃` wedges via `triangleCosGain`). -/
theorem re_dotProduct_star_lapMatrix_mulVec_threeVertexTestVec (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) (a b c : ℝ) :
    (star (threeVertexTestVec φ hst hsr a b c) ⬝ᵥ
        (φ.lapMatrix *ᵥ threeVertexTestVec φ hst hsr a b c)).re =
      a ^ 2 * (G.degree s : ℝ) + b ^ 2 * (G.degree t : ℝ) + c ^ 2 * (G.degree r : ℝ) -
        2 * (a * b + b * c * triangleCosGain φ (s, t, r) + a * c) := by
  let x := threeVertexTestVec φ hst hsr a b c
  have hx0 : ∀ k : V, k ≠ s → k ≠ t → k ≠ r → x k = 0 := fun k ↦
    threeVertexTestVec_apply_of_ne φ hst hsr a b c
  rw [re_dotProduct_star_lapMatrix_mulVec_eq_sub]
  have hdeg : ∑ u : V, (G.degree u : ℝ) * ‖x u‖ ^ 2 =
      a ^ 2 * (G.degree s : ℝ) + b ^ 2 * (G.degree t : ℝ) + c ^ 2 * (G.degree r : ℝ) := by
    rw [sum_eq_add_of_three hst.ne hsr.ne htr_ne _
      (fun k hks hkt hkr ↦ by simp [x, hx0 k hks hkt hkr])]
    simp [x, htr_ne, Complex.norm_real, Circle.norm_coe]; ring
  let g : V → V → ℝ := fun u v ↦ (star (x u) * (φ.adjMatrix u v * x v)).re
  have hinner : ∀ u : V, ∑ v : V, g u v = g u s + g u t + g u r := fun u ↦
    sum_eq_add_of_three hst.ne hsr.ne htr_ne (g u)
      fun v hvs hvt hvr ↦ by simp [g, x, hx0 v hvs hvt hvr]
  have houter : ∑ u : V, ∑ v : V, g u v =
      (g s s + g s t + g s r) + (g t s + g t t + g t r) + (g r s + g r t + g r r) := by
    simp_rw [hinner]
    exact sum_eq_add_of_three hst.ne hsr.ne htr_ne _
      fun u hus hut hur ↦ by simp [g, x, hx0 u hus hut hur]
  have hdiag : ∀ u : V, g u u = 0 := fun u ↦ by simp [g]
  have hxs := threeVertexTestVec_apply_fst φ hst hsr a b c
  have hxt := threeVertexTestVec_apply_snd φ hst hsr a b c
  have hxr := threeVertexTestVec_apply_thd φ hst hsr htr_ne a b c
  obtain ⟨hg_st, hg_ts⟩ := re_adj_pair_unit_eq φ hst a b hxs hxt
  obtain ⟨hg_sr, hg_rs⟩ := re_adj_pair_unit_eq φ hsr a c hxs hxr
  have hg_tr_pair : g t r = b * c * triangleCosGain φ (s, t, r) ∧
      g r t = b * c * triangleCosGain φ (s, t, r) := by
    by_cases htr : G.Adj t r
    · have hcos := triangleCosGain_of_adj φ hst hsr htr
      refine ⟨?_, ?_⟩
      · dsimp only [g, x]
        rw [hxt, hxr, φ.adjMatrix_apply_of_adj htr, re_star_mul_adj_pair, hcos,
          ← φ.coe_ofAdj_symm hsr]
      · dsimp only [g, x]
        rw [hxr, hxt, φ.adjMatrix_apply_of_adj htr.symm, re_star_mul_adj_pair, hcos,
          φ.coe_ofAdj_symm htr]
        have hst_eq : (φ.ofAdj hsr : ℂ) * star (φ.ofAdj htr : ℂ) * star (φ.ofAdj hst : ℂ) =
            star ((φ.ofAdj hst : ℂ) * (φ.ofAdj htr : ℂ) * (φ.ofAdj hsr.symm : ℂ)) := by
          rw [star_mul, star_mul, φ.coe_ofAdj_symm hsr, star_star]; ring
        rw [hst_eq, Complex.star_def, Complex.conj_re, mul_comm c b]
    · simp [g, htr, show ¬ G.Adj r t from fun h ↦ htr h.symm,
        triangleCosGain_eq_zero_of_not_adj φ htr]
  dsimp only [g] at hdiag hg_st hg_ts hg_sr hg_rs hg_tr_pair ⊢
  rw [hdeg, houter]; dsimp only [g]
  rw [hdiag s, hdiag t, hdiag r, hg_st, hg_ts, hg_sr, hg_rs, hg_tr_pair.1, hg_tr_pair.2]; ring

private lemma minLapEigenvalue_le_threeVertex_rayleigh (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r)
    {a b c : ℝ} (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    φ.minLapEigenvalue ≤ a ^ 2 * ((G.degree s : ℝ) - (G.degree r : ℝ)) +
        b ^ 2 * ((G.degree t : ℝ) - (G.degree r : ℝ)) -
        2 * (a * b + b * c * triangleCosGain φ (s, t, r) + a * c) + (G.degree r : ℝ) := by
  have hray := minLapEigenvalue_mul_le_re_dotProduct φ (threeVertexTestVec φ hst hsr a b c)
  rw [sum_norm_sq_threeVertexTestVec φ hst hsr htr_ne, habc, mul_one,
    re_dotProduct_star_lapMatrix_mulVec_threeVertexTestVec φ hst hsr htr_ne] at hray
  exact hray.trans_eq
    (by linear_combination (G.degree r : ℝ) * (by linarith : c ^ 2 = 1 - a ^ 2 - b ^ 2))

/-- Three-vertex Rayleigh upper bound on `λ₁(Φ)` for any triangle `(s, t', r) ∈ triangleTriples G`
and unit weights `a^2 + b^2 + c^2 = 1`. -/
theorem minLapEigenvalue_le_triangle_rayleigh (φ : G.UnitGain) {t : V × V × V}
    (ht : t ∈ triangleTriples G) {a b c : ℝ} (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    φ.minLapEigenvalue ≤ a ^ 2 * ((G.degree t.1 : ℝ) - (G.degree t.2.2 : ℝ)) +
        b ^ 2 * ((G.degree t.2.1 : ℝ) - (G.degree t.2.2 : ℝ)) -
        2 * (a * b + b * c * triangleCosGain φ t + a * c) + (G.degree t.2.2 : ℝ) := by
  rcases t with ⟨s, t', r⟩; obtain ⟨hst, hsr, htr⟩ := (mem_triangleTriples G).mp ht
  exact minLapEigenvalue_le_threeVertex_rayleigh φ hst hsr htr.ne habc

/-- Three-vertex Rayleigh upper bound on `λ₁(Φ)` for any induced `P₃` wedge
`(s, t', r) ∈ wedgeTriples G` and unit weights `a^2 + b^2 + c^2 = 1`. -/
theorem minLapEigenvalue_le_wedge_rayleigh (φ : G.UnitGain) {t : V × V × V}
    (ht : t ∈ wedgeTriples G) {a b c : ℝ} (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    φ.minLapEigenvalue ≤ a ^ 2 * ((G.degree t.1 : ℝ) - (G.degree t.2.2 : ℝ)) +
        b ^ 2 * ((G.degree t.2.1 : ℝ) - (G.degree t.2.2 : ℝ)) -
        2 * (a * b + a * c) + (G.degree t.2.2 : ℝ) := by
  rcases t with ⟨s, t', r⟩; obtain ⟨hst, hsr, hne, htr⟩ := (mem_wedgeTriples G).mp ht
  simpa [triangleCosGain_eq_zero_of_not_adj φ htr] using
    minLapEigenvalue_le_threeVertex_rayleigh φ hst hsr hne habc

private lemma minLapEigenvalue_le_threeVertex_avg (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) :
    φ.minLapEigenvalue ≤ ((G.degree s : ℝ) + (G.degree t : ℝ) + (G.degree r : ℝ) -
        2 * triangleCosGain φ (s, t, r) - 4) / 3 := by
  let a : ℝ := 1 / Real.sqrt 3
  have ha_sq : a ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hle := minLapEigenvalue_le_threeVertex_rayleigh φ hst hsr htr_ne (by linarith)
  rw [ha_sq, show a * a = 1 / 3 by rw [← sq, ha_sq]] at hle; exact hle.trans_eq (by ring)

private lemma minLapEigenvalue_le_threeVertex_ab (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) :
    φ.minLapEigenvalue ≤ ((G.degree s : ℝ) + (G.degree t : ℝ) + 2 * (G.degree r : ℝ) - 2 -
        Real.sqrt (((G.degree s : ℝ) + (G.degree t : ℝ) - 2 * (G.degree r : ℝ) - 2) ^ 2 +
          8 * (triangleCosGain φ (s, t, r) + 1) ^ 2)) / 4 := by
  refine (quad_opt_two_sq_bound (x := φ.minLapEigenvalue)
    (α := (G.degree s : ℝ) + (G.degree t : ℝ) - 2 * (G.degree r : ℝ) - 2)
    (β := triangleCosGain φ (s, t, r) + 1) (d₀ := (G.degree r : ℝ))
    (triangleCosGain_add_one_nonneg φ (s, t, r)) fun a ha ↦ ?_).trans_eq (by ring)
  have hc_sq : (Real.sqrt (1 - 2 * a ^ 2)) ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt (by linarith)
  exact (minLapEigenvalue_le_threeVertex_rayleigh φ hst hsr htr_ne
    (by linarith : a ^ 2 + a ^ 2 + (Real.sqrt (1 - 2 * a ^ 2)) ^ 2 = 1)).trans_eq (by ring)

private lemma minLapEigenvalue_le_threeVertex_ac (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) :
    φ.minLapEigenvalue ≤ ((G.degree s : ℝ) + 2 * (G.degree t : ℝ) + (G.degree r : ℝ) - 2 -
        Real.sqrt (((G.degree s : ℝ) - 2 * (G.degree t : ℝ) + (G.degree r : ℝ) - 2) ^ 2 +
          8 * (triangleCosGain φ (s, t, r) + 1) ^ 2)) / 4 := by
  refine (quad_opt_two_sq_bound (x := φ.minLapEigenvalue)
    (α := (G.degree s : ℝ) - 2 * (G.degree t : ℝ) + (G.degree r : ℝ) - 2)
    (β := triangleCosGain φ (s, t, r) + 1) (d₀ := (G.degree t : ℝ))
    (triangleCosGain_add_one_nonneg φ (s, t, r)) fun a ha ↦ ?_).trans_eq (by ring)
  have hb_sq : (Real.sqrt (1 - 2 * a ^ 2)) ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt (by linarith)
  exact (minLapEigenvalue_le_threeVertex_rayleigh φ hst hsr htr_ne
    (by linarith : a ^ 2 + (Real.sqrt (1 - 2 * a ^ 2)) ^ 2 + a ^ 2 = 1)).trans_eq
    (by linear_combination ((G.degree t : ℝ) - (G.degree r : ℝ)) * hb_sq)

private lemma minLapEigenvalue_le_threeVertex_bc (φ : G.UnitGain) {s t r : V}
    (hst : G.Adj s t) (hsr : G.Adj s r) (htr_ne : t ≠ r) :
    φ.minLapEigenvalue ≤ (2 * (G.degree s : ℝ) + (G.degree t : ℝ) + (G.degree r : ℝ) -
        2 * triangleCosGain φ (s, t, r) -
        Real.sqrt ((2 * (G.degree s : ℝ) - (G.degree t : ℝ) - (G.degree r : ℝ) +
          2 * triangleCosGain φ (s, t, r)) ^ 2 + 32)) / 4 := by
  have hopt := quad_opt_two_sq_bound (x := φ.minLapEigenvalue)
    (α := (G.degree t : ℝ) + (G.degree r : ℝ) - 2 * (G.degree s : ℝ) -
      2 * triangleCosGain φ (s, t, r)) (β := 2) (d₀ := (G.degree s : ℝ)) (by norm_num)
    fun b hb ↦ by
      have ha_sq : (Real.sqrt (1 - 2 * b ^ 2)) ^ 2 = 1 - 2 * b ^ 2 := Real.sq_sqrt (by linarith)
      exact (minLapEigenvalue_le_threeVertex_rayleigh φ hst hsr htr_ne
        (by linarith : (Real.sqrt (1 - 2 * b ^ 2)) ^ 2 + b ^ 2 + b ^ 2 = 1)).trans_eq
        (by linear_combination ((G.degree s : ℝ) - (G.degree r : ℝ)) * ha_sq)
  rw [show ((G.degree t : ℝ) + (G.degree r : ℝ) - 2 * (G.degree s : ℝ) -
        2 * triangleCosGain φ (s, t, r)) ^ 2 + 8 * (2 : ℝ) ^ 2 =
      (2 * (G.degree s : ℝ) - (G.degree t : ℝ) - (G.degree r : ℝ) +
        2 * triangleCosGain φ (s, t, r)) ^ 2 + 32 by ring] at hopt
  exact hopt.trans_eq (by ring)

/-- Equal-weight (`a = b = c`) triangle degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_triangle_avg (φ : G.UnitGain)
    (ht : (triangleTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (triangleTriples G).inf' ht fun t ↦
        ((G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) + (G.degree t.2.2 : ℝ) -
          2 * triangleCosGain φ t - 4) / 3 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, htr⟩ := (mem_triangleTriples G).mp hmem
  exact minLapEigenvalue_le_threeVertex_avg φ hst hsr htr.ne

/-- Optimal `a = b` triangle degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_triangle_ab (φ : G.UnitGain)
    (ht : (triangleTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (triangleTriples G).inf' ht fun t ↦
        ((G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) + 2 * (G.degree t.2.2 : ℝ) - 2 -
          Real.sqrt (((G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) -
            2 * (G.degree t.2.2 : ℝ) - 2) ^ 2 + 8 * (triangleCosGain φ t + 1) ^ 2)) / 4 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, htr⟩ := (mem_triangleTriples G).mp hmem
  exact minLapEigenvalue_le_threeVertex_ab φ hst hsr htr.ne

/-- Optimal `a = c` triangle degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_triangle_ac (φ : G.UnitGain)
    (ht : (triangleTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (triangleTriples G).inf' ht fun t ↦
        ((G.degree t.1 : ℝ) + 2 * (G.degree t.2.1 : ℝ) + (G.degree t.2.2 : ℝ) - 2 -
          Real.sqrt (((G.degree t.1 : ℝ) + (G.degree t.2.2 : ℝ) -
            2 * (G.degree t.2.1 : ℝ) - 2) ^ 2 + 8 * (triangleCosGain φ t + 1) ^ 2)) / 4 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, htr⟩ := (mem_triangleTriples G).mp hmem
  have hle := minLapEigenvalue_le_threeVertex_ac φ hst hsr htr.ne
  rwa [show ((G.degree s : ℝ) - 2 * (G.degree t' : ℝ) + (G.degree r : ℝ) - 2) ^ 2 =
    ((G.degree s : ℝ) + (G.degree r : ℝ) - 2 * (G.degree t' : ℝ) - 2) ^ 2 by ring] at hle

/-- Optimal `b = c` triangle degree upper bound on `λ₁(Φ)` (with `+ 2 * triangleCosGain φ t`
inside the square root). -/
theorem minLapEigenvalue_le_inf'_triangle_bc (φ : G.UnitGain)
    (ht : (triangleTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (triangleTriples G).inf' ht fun t ↦
        (2 * (G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) + (G.degree t.2.2 : ℝ) -
          2 * triangleCosGain φ t -
          Real.sqrt ((2 * (G.degree t.1 : ℝ) - (G.degree t.2.1 : ℝ) - (G.degree t.2.2 : ℝ) +
            2 * triangleCosGain φ t) ^ 2 + 32)) / 4 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, htr⟩ := (mem_triangleTriples G).mp hmem
  exact minLapEigenvalue_le_threeVertex_bc φ hst hsr htr.ne

/-- Equal-weight (`a = b = c`) induced `P₃` degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_wedge_avg (φ : G.UnitGain)
    (hw : (wedgeTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (wedgeTriples G).inf' hw fun t ↦
        ((G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) + (G.degree t.2.2 : ℝ) - 4) / 3 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, hne, htr⟩ := (mem_wedgeTriples G).mp hmem
  simpa [triangleCosGain_eq_zero_of_not_adj φ htr] using
    minLapEigenvalue_le_threeVertex_avg φ hst hsr hne

/-- Optimal `a = b` induced `P₃` degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_wedge_ab (φ : G.UnitGain)
    (hw : (wedgeTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (wedgeTriples G).inf' hw fun t ↦
        ((G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) + 2 * (G.degree t.2.2 : ℝ) - 2 -
          Real.sqrt (((G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) -
            2 * (G.degree t.2.2 : ℝ) - 2) ^ 2 + 8)) / 4 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, hne, htr⟩ := (mem_wedgeTriples G).mp hmem
  simpa [triangleCosGain_eq_zero_of_not_adj φ htr] using
    minLapEigenvalue_le_threeVertex_ab φ hst hsr hne

/-- Optimal `a = c` induced `P₃` degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_wedge_ac (φ : G.UnitGain)
    (hw : (wedgeTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (wedgeTriples G).inf' hw fun t ↦
        ((G.degree t.1 : ℝ) + 2 * (G.degree t.2.1 : ℝ) + (G.degree t.2.2 : ℝ) - 2 -
          Real.sqrt (((G.degree t.1 : ℝ) - 2 * (G.degree t.2.1 : ℝ) +
            (G.degree t.2.2 : ℝ) - 2) ^ 2 + 8)) / 4 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, hne, htr⟩ := (mem_wedgeTriples G).mp hmem
  simpa [triangleCosGain_eq_zero_of_not_adj φ htr] using
    minLapEigenvalue_le_threeVertex_ac φ hst hsr hne

/-- Optimal `b = c` induced `P₃` degree upper bound on `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_inf'_wedge_bc (φ : G.UnitGain)
    (hw : (wedgeTriples G).Nonempty) :
    φ.minLapEigenvalue ≤ (wedgeTriples G).inf' hw fun t ↦
        (2 * (G.degree t.1 : ℝ) + (G.degree t.2.1 : ℝ) + (G.degree t.2.2 : ℝ) -
          Real.sqrt ((2 * (G.degree t.1 : ℝ) - (G.degree t.2.1 : ℝ) -
            (G.degree t.2.2 : ℝ)) ^ 2 + 32)) / 4 := by
  refine Finset.le_inf' _ _ fun ⟨s, t', r⟩ hmem ↦ ?_
  obtain ⟨hst, hsr, hne, htr⟩ := (mem_wedgeTriples G).mp hmem
  simpa [triangleCosGain_eq_zero_of_not_adj φ htr] using
    minLapEigenvalue_le_threeVertex_bc φ hst hsr hne

end ThreeVertexBounds

end Papers.arxiv_2102_07560
