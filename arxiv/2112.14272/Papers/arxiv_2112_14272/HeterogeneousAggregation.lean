module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.SphereMatrixFunctionals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heterogeneous Sphere–Matrix Practical Aggregation and Section 6.2 Counterexamples

This module formalizes Section 6.2 (`\label{sec:6.2}`, Theorem `\label{T6.2}`) from Seung-Yeal Ha,
Dohyun Kim, and Hansol Park, *An algebraic approach for the weak coupling of multiple Lohe tensor
models* (`arXiv:2112.14272v1`, `main.tex` lines 2154–2230),
together with counterexamples to the literal text of Theorem `\label{T6.2}` and a non-degenerate
heterogeneous witness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14272.sphereMatrix_heterogeneous_asymptotic_bound`:
  repaired fixed-`κ` invariance and finite-time trapping bounds on `smSphereDiam` and `smMatDiam`
  under the joint coupling thresholds `8 D(Ω) < κ γ_U` and `8 D(A) < κ (2 - B_U) √B_U`.
- `Papers.arxiv_2112_14272.sphereMatrix_practical_aggregation_heterogeneous`:
  repaired Theorem 6.2 establishing `ExhibitsPracticalAggregation` as `κ → ∞`.
- `Papers.arxiv_2112_14272.t62_min_counterexample`:
  concrete `S¹ × SO(2)` counterexample (`N = 2, d = 2, n = 2, κ = 1`) satisfying all literal
  hypotheses of Theorem 6.2 with `min` in `\eqref{F-16-1}` where `‖x t_m 0 - x t_m 1‖ = 2` on
  an unbounded sequence `t_m ≥ m`, refuting `limsup D(X) ≤ 1 - √(...)`.
- `Papers.arxiv_2112_14272.t62_align_decrease_counterexample`:
  concrete `S¹ × SO(2)` counterexample (`N = 2, d = 2, n = 2, κ = 10`) satisfying both literal and
  repaired hypotheses of Theorem 6.2 where `smSphereAlign` and `smMatDiam` both decrease strictly
  on `(0, T)`.
- `Papers.arxiv_2112_14272.sphereMatrix_practical_aggregation_heterogeneous_witness`:
  non-degenerate heterogeneous witness (`Ω 0 ≠ Ω 1`, `A 0 ≠ A 1`, `x₀ 0 ≠ x₀ 1`, `U₀ 0 ≠ U₀ 1`).

## Source correspondence & discrepancy notes

- `main.tex` lines 2154–2230 (`arXiv:2112.14272v1`): Section 6.2
  and Theorem `\label{T6.2}`.
- In `main.tex` line 2167 (`\eqref{F-16-1}`), the coupling threshold writes `min` instead of `max`,
  allowing `κ = 1` to fail sphere aggregation (`t62_min_counterexample`).
- In `main.tex` line 2171, the asymptotic bound on `limsup D(X)` omits the outer square root.
- In `main.tex` lines 2200 and 2215, the proof claims strict initial increase of `A(X(t))` and
  initial increase of `D(U(t))`, both of which are falsified by `t62_align_decrease_counterexample`;
  lines 2206–2208 omit factors of `2` and `‖I_n - G_{ij}‖_F` in the free-drift estimate.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Auxiliary Bounds and Repaired Theorem 6.2 -/

section RepairedTheorem62

private lemma smSphereAlign_eq_min {N d : ℕ} (hN : 0 < N)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} :
    ∃ p : Fin N × Fin N, smSphereAlign hN X = ⟪X p.1, X p.2⟫_ℝ := by
  rw [smSphereAlign_def]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun q ↦ ⟪X q.1, X q.2⟫_ℝ)
  exact ⟨p, hp⟩

private lemma smSphereDiam_eq_max {N d : ℕ} (hN : 0 < N)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} :
    ∃ p : Fin N × Fin N, smSphereDiam hN X = ‖X p.1 - X p.2‖ := by
  rw [smSphereDiam_def]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun q ↦ ‖X q.1 - X q.2‖)
  exact ⟨p, hp⟩

private lemma smMatDiam_eq_max {N n : ℕ} (hN : 0 < N) {U : Fin N → Matrix (Fin n) (Fin n) ℝ} :
    ∃ p : Fin N × Fin N, smMatDiam hN U = ‖U p.1 - U p.2‖ := by
  rw [smMatDiam_def]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun q ↦ ‖U q.1 - U q.2‖)
  exact ⟨p, hp⟩

private lemma smMatDiam_sq_lt_two {N n : ℕ} (hN : 0 < N) {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU₀ : smMatDiam hN U₀ < Real.sqrt 2) : smMatDiam hN U₀ ^ 2 < 2 :=
  ((sq_lt_sq₀ (smMatDiam_nonneg hN U₀) (Real.sqrt_nonneg 2)).2 hU₀).trans_eq
    (Real.sq_sqrt zero_le_two)

private lemma sphereMatrix_joint_invariant {N d n : ℕ} (hN : 0 < N) (hn : 0 < n) {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 1 / 2 < smSphereAlign hN x₀) (hU₀ : smMatDiam hN U₀ < Real.sqrt 2)
    (hκ_Ω : 8 * smMatDiam hN Ω < κ * ((n : ℝ) - ((smMatDiam hN U₀ ^ 2 + 2) / 2) / 2))
    (hκ_A : 8 * smMatDiam hN A <
      κ * (2 - (smMatDiam hN U₀ ^ 2 + 2) / 2) * Real.sqrt ((smMatDiam hN U₀ ^ 2 + 2) / 2))
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) :
    let B_U := (smMatDiam hN U₀ ^ 2 + 2) / 2
    let γ_U := (n : ℝ) - B_U / 2
    ∀ t ≥ 0, (∀ p q, 1 / 2 < ⟪x t p, x t q⟫_ℝ) ∧ (∀ p q, ‖U t p - U t q‖ ^ 2 < B_U) ∧
      (1 / 2 < smSphereAlign hN (x t) ∧ smMatDiam hN (U t) ^ 2 < B_U ∧
        γ_U < smMatAlign hN (U t)) := by
  intro B_U γ_U
  have hU₀_sq : smMatDiam hN U₀ ^ 2 < 2 := smMatDiam_sq_lt_two hN hU₀
  have hB_ge1 : 1 ≤ B_U := by dsimp [B_U]; linarith [sq_nonneg (smMatDiam hN U₀)]
  have hB_pos : 0 < B_U := by linarith
  have hB_lt2 : B_U < 2 := by dsimp [B_U]; linarith
  have hB_sq_pos : 0 < Real.sqrt B_U := Real.sqrt_pos.2 hB_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ_pos : 0 < γ_U := by dsimp [γ_U]; linarith
  have hΩ_nn : 0 ≤ smMatDiam hN Ω := smMatDiam_nonneg hN Ω
  have hκγ : 0 < κ * γ_U := (mul_nonneg (by norm_num) hΩ_nn).trans_lt hκ_Ω
  have hκ_pos : 0 < κ := (mul_pos_iff_of_pos_right hγ_pos).1 hκγ
  let f : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, t => 1 / 2 - ⟪x t p.1, x t p.2⟫_ℝ
    | .inr p, t => ‖U t p.1 - U t p.2‖ ^ 2 - B_U
  let f' : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, t => -(⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ +
        (κ / (N : ℝ)) * ∑ k : Fin N,
          ((U t p.1 * (U t k)ᵀ).trace *
              (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
           (U t p.2 * (U t k)ᵀ).trace *
              (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ)))
    | .inr p, t => -2 * (U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace -
        (κ / (N : ℝ)) * ∑ k : Fin N,
          (⟪x t p.1, x t k⟫_ℝ *
              (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)).trace +
           ⟪x t p.2, x t k⟫_ℝ *
              (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)).trace)
  have hcont : ∀ c, ContinuousOn (f c) (Ici 0) := fun c ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · have hxc : ∀ k, Continuous (fun s ↦ x s k) := fun k ↦
        continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_x s k).continuousAt
      exact (continuous_const.sub ((hxc i).inner (hxc j))).continuousOn
    · have hUc : ∀ k, Continuous (fun s ↦ U s k) := fun k ↦
        continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_U s k).continuousAt
      exact (((((hUc i).sub (hUc j)).norm).pow 2).sub continuous_const).continuousOn
  have hderiv : ∀ c, ∀ t > 0, HasDerivAt (f c) (f' c t) t := fun c t _ ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · refine ((hasDerivAt_const t (1 / 2 : ℝ)).sub
        (hasDerivAt_inner_sphereMatrix hsol t i j)).congr_deriv ?_
      dsimp [f']; ring
    · exact (hasDerivAt_norm_sub_sq_mat_sphereMatrix hsol t i j).sub_const B_U
  have hf0 : ∀ c, f c 0 < 0 := fun c ↦ by
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · dsimp [f]; rw [hsol.init_x i, hsol.init_x j]
      linarith [smSphereAlign_le hN x₀ i j]
    · dsimp [f]; rw [hsol.init_U i, hsol.init_U j]
      have hle : ‖U₀ i - U₀ j‖ ^ 2 ≤ smMatDiam hN U₀ ^ 2 := by
        have h1 := le_smMatDiam hN U₀ i j
        have h2 := norm_nonneg (U₀ i - U₀ j)
        nlinarith
      dsimp [B_U]; linarith
  have hmax : ∀ t > 0, ∀ c, (∀ c', f c' t ≤ 0) → f c t = 0 → f' c t < 0 := by
    intro t _ c hle heq
    have hx1 : ∀ k, ‖x t k‖ = 1 := fun k ↦ hsol.norm_eq_one t k
    have hUO : ∀ k, U t k ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun k ↦
      hsol.mem_orthogonalGroup t k
    have hx_ge : ∀ p q, 1 / 2 ≤ ⟪x t p, x t q⟫_ℝ := fun p q ↦ by
      have h := hle (.inl (p, q)); dsimp [f] at h; linarith
    have hU_le : ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ B_U := fun p q ↦ by
      have h := hle (.inr (p, q)); dsimp [f] at h; linarith
    have hU_tr : ∀ p q, γ_U ≤ (U t p * (U t q)ᵀ).trace := fun p q ↦ by
      have hsq := norm_sub_sq_mat_SO (hUO p) (hUO q)
      have hle_pq := hU_le p q
      dsimp [γ_U]; linarith
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · have hij : ⟪x t i, x t j⟫_ℝ = 1 / 2 := by dsimp [f] at heq; linarith
      have hcpl := inner_homog_at_min_ge hκ_pos.le hN hx1 hγ_pos.le hU_tr
        (by linarith : 0 < ⟪x t i, x t j⟫_ℝ) (fun p q ↦ by linarith [hx_ge p q])
      have hfree : |⟪x t i, (Ω j - Ω i).toEuclideanLin (x t j)⟫_ℝ| ≤ smMatDiam hN Ω :=
        (abs_inner_toEuclideanLin_le (hx1 i) (hx1 j) (Ω j - Ω i)).trans
          (le_smMatDiam hN Ω j i)
      have hfree_ge : -smMatDiam hN Ω ≤ ⟪x t i, (Ω j - Ω i).toEuclideanLin (x t j)⟫_ℝ :=
        neg_le_of_abs_le hfree
      have hκ_Ω' : 8 * smMatDiam hN Ω < κ * γ_U := hκ_Ω
      dsimp [f']
      rw [hij] at hcpl ⊢
      linarith
    · have hij : ‖U t i - U t j‖ ^ 2 = B_U := by dsimp [f] at heq; linarith
      have hcpl := mat_haRyoo_coupling_le hκ_pos.le hN (by norm_num : (0 : ℝ) ≤ 1 / 2) hx_ge hUO
        (by linarith [hB_lt2] : ‖U t i - U t j‖ ^ 2 ≤ 2) (fun p q ↦ by linarith [hU_le p q])
      rw [hij] at hcpl
      have hA_skew : (A i - A j)ᵀ = -(A i - A j) := by
        rw [Matrix.transpose_sub, hsol.skew_A i, hsol.skew_A j]; abel
      have hfree_abs := abs_trace_mul_skew_le (U t i * (U t j)ᵀ) hA_skew
      have hj_orth : U t j * (U t j)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hUO j)
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U t i) hj_orth] at hfree_abs
      have hnorm_eq : ‖U t i - U t j‖ = Real.sqrt B_U := by
        rw [← hij, Real.sqrt_sq (norm_nonneg _)]
      have hfree_le : -2 * (U t i * (U t j)ᵀ * (A i - A j)).trace ≤
          2 * Real.sqrt B_U * smMatDiam hN A := by
        have h1 : -(U t i * (U t j)ᵀ * (A i - A j)).trace ≤
            |(U t i * (U t j)ᵀ * (A i - A j)).trace| := neg_le_abs _
        have h2 : ‖U t i - U t j‖ * ‖A i - A j‖ ≤ Real.sqrt B_U * smMatDiam hN A := by
          rw [hnorm_eq]; exact mul_le_mul_of_nonneg_left (le_smMatDiam hN A i j) hB_sq_pos.le
        linarith
      have hlt : 2 * Real.sqrt B_U * smMatDiam hN A < (κ * (1 / 2) / 2) * (2 - B_U) * B_U := by
        have hB_sq : Real.sqrt B_U * Real.sqrt B_U = B_U := Real.mul_self_sqrt hB_pos.le
        have hmul : 8 * Real.sqrt B_U * smMatDiam hN A <
            (κ * (2 - B_U) * Real.sqrt B_U) * Real.sqrt B_U := by
          have h1 : 8 * Real.sqrt B_U * smMatDiam hN A = Real.sqrt B_U * (8 * smMatDiam hN A) := by
            ring
          rw [h1, mul_comm (κ * (2 - B_U) * Real.sqrt B_U)]
          exact mul_lt_mul_of_pos_left hκ_A hB_sq_pos
        calc 2 * Real.sqrt B_U * smMatDiam hN A
            = (8 * Real.sqrt B_U * smMatDiam hN A) / 4 := by ring
          _ < ((κ * (2 - B_U) * Real.sqrt B_U) * Real.sqrt B_U) / 4 := by linarith
          _ = (κ * (1 / 2) / 2) * (2 - B_U) * B_U := by
              rw [mul_assoc (κ * (2 - B_U)), hB_sq]; ring
      dsimp [f']; linarith
  have hinv := forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv hf0 hmax
  intro t ht
  have hx_lt : ∀ p q, 1 / 2 < ⟪x t p, x t q⟫_ℝ := fun p q ↦ by
    have h := hinv t ht (.inl (p, q)); dsimp [f] at h; linarith
  have hU_lt : ∀ p q, ‖U t p - U t q‖ ^ 2 < B_U := fun p q ↦ by
    have h := hinv t ht (.inr (p, q)); dsimp [f] at h; linarith
  obtain ⟨px, hpx⟩ := smSphereAlign_eq_min hN (X := x t)
  obtain ⟨pU, hpU⟩ := smMatDiam_eq_max hN (U := U t)
  have hx_align : 1 / 2 < smSphereAlign hN (x t) := by rw [hpx]; exact hx_lt px.1 px.2
  have hU_diam : smMatDiam hN (U t) ^ 2 < B_U := by rw [hpU]; exact hU_lt pU.1 pU.2
  have hU_align : γ_U < smMatAlign hN (U t) := by
    rw [smMatAlign_eq_dim_sub_half_smMatDiam_sq hN (fun j ↦ hsol.mem_orthogonalGroup t j)]
    dsimp [γ_U]; linarith
  exact ⟨hx_lt, hU_lt, hx_align, hU_diam, hU_align⟩

private lemma limsup_sphereDiam_le_linear {N d n : ℕ} (hN : 0 < N) (hn : 0 < n) {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hκ_pos : 0 < κ) (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U)
    {γ_U : ℝ} (hγ_pos : 0 < γ_U)
    (hx_half : ∀ t ≥ 0, ∀ p q, 1 / 2 < ⟪x t p, x t q⟫_ℝ)
    (hU_align : ∀ t ≥ 0, γ_U < smMatAlign hN (U t)) :
    Filter.limsup (fun t ↦ smSphereDiam hN (x t)) atTop ≤
      8 * smMatDiam hN Ω / (κ * γ_U) := by
  let _ := hn
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let u : ℝ := 8 * smMatDiam hN Ω / (κ * γ_U)
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) (smMatDiam_nonneg hN Ω))
    (mul_pos hκ_pos hγ_pos).le
  have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ smSphereDiam hN (x t)) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun t ↦ smSphereDiam_nonneg hN (x t)
  refine le_of_forall_gt_imp_ge_of_dense fun C hC ↦ ?_
  have hC_pos : 0 < C := hu_nn.trans_lt hC
  by_cases hC1 : 1 ≤ C
  · refine Filter.limsup_le_of_le h_cobdd (eventually_atTop.2 ⟨0, fun t ht ↦ ?_⟩)
    obtain ⟨p, hp⟩ := smSphereDiam_eq_max hN (X := x t)
    have hsq : smSphereDiam hN (x t) ^ 2 < 1 := by
      rw [hp, norm_sub_sq_sphere (hsol.norm_eq_one t p.1) (hsol.norm_eq_one t p.2)]
      linarith [hx_half t ht p.1 p.2]
    have hlt1 : smSphereDiam hN (x t) < 1 :=
      (sq_lt_sq₀ (smSphereDiam_nonneg hN (x t)) zero_le_one).1 (by linarith)
    exact hlt1.le.trans hC1
  · push Not at hC1
    let hLevel : ℝ := 1 - C ^ 2 / 2
    let δ : ℝ := C * ((κ * γ_U / 8) * C - smMatDiam hN Ω)
    have hC_sub : 0 < (κ * γ_U / 8) * C - smMatDiam hN Ω := by
      have h1 : 8 * smMatDiam hN Ω < C * (κ * γ_U) := (div_lt_iff₀ (mul_pos hκ_pos hγ_pos)).1 hC
      linarith
    have hδ : 0 < δ := mul_pos hC_pos hC_sub
    let f : Fin N × Fin N → ℝ → ℝ := fun p t ↦ ⟪x t p.1, x t p.2⟫_ℝ
    let f' : Fin N × Fin N → ℝ → ℝ := fun p t ↦
      ⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ + (κ / (N : ℝ)) * ∑ k : Fin N,
        ((U t p.1 * (U t k)ᵀ).trace *
            (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
         (U t p.2 * (U t k)ᵀ).trace *
            (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ))
    have hcont : ∀ p, ContinuousOn (f p) (Ici 0) := fun p ↦ by
      have hxc : ∀ k, Continuous (fun s ↦ x s k) := fun k ↦
        continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_x s k).continuousAt
      exact ((hxc p.1).inner (hxc p.2)).continuousOn
    have hderiv : ∀ p, ∀ t > 0, HasDerivAt (f p) (f' p t) t := fun p t _ ↦
      hasDerivAt_inner_sphereMatrix hsol t p.1 p.2
    have hpos : ∀ t > 0, ∀ p : Fin N × Fin N, f p t ≤ hLevel →
        f p t = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ f q t) → δ ≤ f' p t := by
      intro t ht p hle hmin
      have hmin_pq : ∀ r s, ⟪x t p.1, x t p.2⟫_ℝ ≤ ⟪x t r, x t s⟫_ℝ := fun r s ↦ by
        change f p t ≤ f (r, s) t
        rw [hmin]
        exact Finset.inf'_le (fun q ↦ f q t) (Finset.mem_univ (r, s))
      have hU_ge : ∀ r s, γ_U ≤ (U t r * (U t s)ᵀ).trace := fun r s ↦
        (hU_align t ht.le).le.trans (smMatAlign_le hN (U t) r s)
      have hcpl := inner_homog_at_min_ge hκ_pos.le hN (fun k ↦ hsol.norm_eq_one t k) hγ_pos.le
        hU_ge (by linarith [hx_half t ht.le p.1 p.2]) hmin_pq
      have h_half_p : 1 / 2 ≤ ⟪x t p.1, x t p.2⟫_ℝ := (hx_half t ht.le p.1 p.2).le
      have hle1 : ⟪x t p.1, x t p.2⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans
          (by rw [hsol.norm_eq_one t p.1, hsol.norm_eq_one t p.2, mul_one])
      have h1_nn : 0 ≤ 1 - ⟪x t p.1, x t p.2⟫_ℝ := by linarith
      have hcpl2 : (κ * γ_U / 8) * ‖x t p.1 - x t p.2‖ ^ 2 ≤
          (κ * γ_U / 2) * ⟪x t p.1, x t p.2⟫_ℝ * (1 - ⟪x t p.1, x t p.2⟫_ℝ) := by
        rw [norm_sub_sq_sphere (hsol.norm_eq_one t p.1) (hsol.norm_eq_one t p.2)]
        have hcoef : (κ * γ_U / 4) ≤ (κ * γ_U / 2) * ⟪x t p.1, x t p.2⟫_ℝ := by
          nlinarith [mul_pos hκ_pos hγ_pos]
        nlinarith
      have hΩ_skew : (Ω p.2 - Ω p.1)ᵀ = -(Ω p.2 - Ω p.1) := by
        rw [Matrix.transpose_sub, hsol.skew_omega p.2, hsol.skew_omega p.1]; abel
      have hfree_abs : |⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ| ≤
          ‖x t p.1 - x t p.2‖ * smMatDiam hN Ω :=
        (abs_inner_skew_le (hsol.norm_eq_one t p.2) hΩ_skew).trans
          (mul_le_mul_of_nonneg_left (le_smMatDiam hN Ω p.2 p.1) (norm_nonneg _))
      have hfree_ge : -(‖x t p.1 - x t p.2‖ * smMatDiam hN Ω) ≤
          ⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ := neg_le_of_abs_le hfree_abs
      have hC_le_norm : C ≤ ‖x t p.1 - x t p.2‖ := by
        have hsq : C ^ 2 ≤ ‖x t p.1 - x t p.2‖ ^ 2 := by
          rw [norm_sub_sq_sphere (hsol.norm_eq_one t p.1) (hsol.norm_eq_one t p.2)]
          dsimp [f, hLevel] at hle; linarith
        exact (sq_le_sq₀ hC_pos.le (norm_nonneg _)).1 hsq
      have hmono : δ ≤ (κ * γ_U / 8) * ‖x t p.1 - x t p.2‖ ^ 2 -
          ‖x t p.1 - x t p.2‖ * smMatDiam hN Ω := by
        have hlin : (κ * γ_U / 8) * C - smMatDiam hN Ω ≤
            (κ * γ_U / 8) * ‖x t p.1 - x t p.2‖ - smMatDiam hN Ω := by
          have hpos' : 0 ≤ κ * γ_U / 8 := by positivity
          nlinarith
        have h1 : δ ≤ ‖x t p.1 - x t p.2‖ * ((κ * γ_U / 8) * ‖x t p.1 - x t p.2‖ -
            smMatDiam hN Ω) :=
          mul_le_mul hC_le_norm hlin hC_sub.le (norm_nonneg _)
        linarith
      dsimp [f']; linarith
    obtain ⟨T, -, hT⟩ := exists_forall_gt_of_hasDerivAt_at_min_pos hδ hcont hderiv
      (fun t ht p ↦ hx_half t ht p.1 p.2) hpos
    refine Filter.limsup_le_of_le h_cobdd (eventually_atTop.2 ⟨T, fun t ht ↦ ?_⟩)
    obtain ⟨p, hp⟩ := smSphereDiam_eq_max hN (X := x t)
    have hsq : smSphereDiam hN (x t) ^ 2 < C ^ 2 := by
      rw [hp, norm_sub_sq_sphere (hsol.norm_eq_one t p.1) (hsol.norm_eq_one t p.2)]
      have hp' : hLevel < ⟪x t p.1, x t p.2⟫_ℝ := hT t ht p
      dsimp [hLevel] at hp'; linarith
    exact ((sq_lt_sq₀ (smSphereDiam_nonneg hN (x t)) hC_pos.le).1 hsq).le

private lemma limsup_sphereDiam_le_sqrt {N d n : ℕ} (hN : 0 < N) (hn : 0 < n) {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hκ_pos : 0 < κ) (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U)
    {γ_U : ℝ} (hγ_pos : 0 < γ_U)
    (hκ_Ω : 8 * smMatDiam hN Ω < κ * γ_U)
    (hx_half : ∀ t ≥ 0, ∀ p q, 1 / 2 < ⟪x t p, x t q⟫_ℝ)
    (hU_align : ∀ t ≥ 0, γ_U < smMatAlign hN (U t)) :
    Filter.limsup (fun t ↦ smSphereDiam hN (x t)) atTop ≤
      Real.sqrt (1 - Real.sqrt (1 - 8 * smMatDiam hN Ω / (κ * γ_U))) := by
  let _ := hn
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let u : ℝ := 8 * smMatDiam hN Ω / (κ * γ_U)
  have hu_lt1 : u < 1 := (div_lt_one (mul_pos hκ_pos hγ_pos)).2 hκ_Ω
  let r : ℝ := Real.sqrt (1 - u)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr_sq : r ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  let hTarget : ℝ := (1 + r) / 2
  have hT_gt : 1 / 2 < hTarget := by dsimp [hTarget]; linarith
  have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ smSphereDiam hN (x t)) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun t ↦ smSphereDiam_nonneg hN (x t)
  refine le_of_forall_gt_imp_ge_of_dense fun C hC ↦ ?_
  have hC_pos : 0 < C := (Real.sqrt_nonneg _).trans_lt hC
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) (smMatDiam_nonneg hN Ω))
    (mul_pos hκ_pos hγ_pos).le
  have hr_le1 : r ≤ 1 :=
    (sq_le_sq₀ hr_pos.le zero_le_one).1 (by rw [hr_sq, one_pow]; linarith)
  have hC_sq : 1 - r < C ^ 2 := by
    have h1 : Real.sqrt (1 - r) ^ 2 < C ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - r)]) hC
    rwa [Real.sq_sqrt (by linarith)] at h1
  have h_one_sub : 1 - C ^ 2 / 2 < hTarget := by dsimp [hTarget]; linarith
  let hLevel : ℝ := (max (1 / 2) (1 - C ^ 2 / 2) + hTarget) / 2
  have hL_gt : 1 / 2 < hLevel := by
    have hmax_lt : max (1 / 2) (1 - C ^ 2 / 2) < hTarget := max_lt hT_gt h_one_sub
    have h1 : 1 / 2 ≤ max (1 / 2) (1 - C ^ 2 / 2) := le_max_left _ _
    dsimp [hLevel]; linarith
  have hL_lt : hLevel < hTarget := by
    have hmax_lt : max (1 / 2) (1 - C ^ 2 / 2) < hTarget := max_lt hT_gt h_one_sub
    dsimp [hLevel]; linarith
  have hL_gt_C : 1 - C ^ 2 / 2 < hLevel := by
    have h1 : 1 - C ^ 2 / 2 ≤ max (1 / 2) (1 - C ^ 2 / 2) := le_max_right _ _
    have hmax_lt : max (1 / 2) (1 - C ^ 2 / 2) < hTarget := max_lt hT_gt h_one_sub
    dsimp [hLevel]; linarith
  have hTarget_val : (κ * γ_U / 2) * (hTarget * (1 - hTarget)) = smMatDiam hN Ω := by
    have h1 : hTarget * (1 - hTarget) = u / 4 := by
      dsimp [hTarget]
      calc ((1 + r) / 2) * (1 - (1 + r) / 2) = (1 - r ^ 2) / 4 := by ring
        _ = (1 - (1 - u)) / 4 := by rw [hr_sq]
        _ = u / 4 := by ring
    rw [h1]
    dsimp [u]
    have hne : κ * γ_U ≠ 0 := (mul_pos hκ_pos hγ_pos).ne'
    field_simp; ring
  let δ : ℝ := (κ * γ_U / 2) * (hLevel * (1 - hLevel)) - smMatDiam hN Ω
  have hδ : 0 < δ := by
    have hdiff : hLevel * (1 - hLevel) - hTarget * (1 - hTarget) =
        (hTarget - hLevel) * (hLevel + hTarget - 1) := by ring
    have hpos1 : 0 < (hTarget - hLevel) * (hLevel + hTarget - 1) :=
      mul_pos (by linarith) (by linarith)
    have hpos2 : 0 < κ * γ_U / 2 := div_pos (mul_pos hκ_pos hγ_pos) two_pos
    dsimp [δ]; rw [← hTarget_val]; nlinarith
  let f : Fin N × Fin N → ℝ → ℝ := fun p t ↦ ⟪x t p.1, x t p.2⟫_ℝ
  let f' : Fin N × Fin N → ℝ → ℝ := fun p t ↦
    ⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ + (κ / (N : ℝ)) * ∑ k : Fin N,
      ((U t p.1 * (U t k)ᵀ).trace *
          (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
       (U t p.2 * (U t k)ᵀ).trace *
          (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ))
  have hcont : ∀ p, ContinuousOn (f p) (Ici 0) := fun p ↦ by
    have hxc : ∀ k, Continuous (fun s ↦ x s k) := fun k ↦
      continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_x s k).continuousAt
    exact ((hxc p.1).inner (hxc p.2)).continuousOn
  have hderiv : ∀ p, ∀ t > 0, HasDerivAt (f p) (f' p t) t := fun p t _ ↦
    hasDerivAt_inner_sphereMatrix hsol t p.1 p.2
  have hpos : ∀ t > 0, ∀ p : Fin N × Fin N, f p t ≤ hLevel →
      f p t = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ f q t) → δ ≤ f' p t := by
    intro t ht p hle hmin
    have hmin_pq : ∀ r s, ⟪x t p.1, x t p.2⟫_ℝ ≤ ⟪x t r, x t s⟫_ℝ := fun r s ↦ by
      change f p t ≤ f (r, s) t
      rw [hmin]
      exact Finset.inf'_le (fun q ↦ f q t) (Finset.mem_univ (r, s))
    have hU_ge : ∀ r s, γ_U ≤ (U t r * (U t s)ᵀ).trace := fun r s ↦
      (hU_align t ht.le).le.trans (smMatAlign_le hN (U t) r s)
    have hcpl := inner_homog_at_min_ge hκ_pos.le hN (fun k ↦ hsol.norm_eq_one t k) hγ_pos.le
      hU_ge (by linarith [hx_half t ht.le p.1 p.2]) hmin_pq
    have hfree_abs : |⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ| ≤ smMatDiam hN Ω :=
      (abs_inner_toEuclideanLin_le (hsol.norm_eq_one t p.1) (hsol.norm_eq_one t p.2)
        (Ω p.2 - Ω p.1)).trans (le_smMatDiam hN Ω p.2 p.1)
    have hfree_ge : -smMatDiam hN Ω ≤ ⟪x t p.1, (Ω p.2 - Ω p.1).toEuclideanLin (x t p.2)⟫_ℝ :=
      neg_le_of_abs_le hfree_abs
    have hq_ge : hLevel * (1 - hLevel) ≤ ⟪x t p.1, x t p.2⟫_ℝ * (1 - ⟪x t p.1, x t p.2⟫_ℝ) := by
      have hdiff : ⟪x t p.1, x t p.2⟫_ℝ * (1 - ⟪x t p.1, x t p.2⟫_ℝ) - hLevel * (1 - hLevel) =
          (hLevel - ⟪x t p.1, x t p.2⟫_ℝ) * (⟪x t p.1, x t p.2⟫_ℝ + hLevel - 1) := by ring
      have h1 : 0 ≤ hLevel - ⟪x t p.1, x t p.2⟫_ℝ := by dsimp [f] at hle; linarith
      have h2 : 0 ≤ ⟪x t p.1, x t p.2⟫_ℝ + hLevel - 1 := by
        linarith [hx_half t ht.le p.1 p.2]
      linarith [mul_nonneg h1 h2]
    have hpos2 : 0 ≤ κ * γ_U / 2 := (div_pos (mul_pos hκ_pos hγ_pos) two_pos).le
    have h1 := mul_le_mul_of_nonneg_left hq_ge hpos2
    dsimp [f', δ]; linarith
  obtain ⟨T, -, hT⟩ := exists_forall_gt_of_hasDerivAt_at_min_pos hδ hcont hderiv
    (fun t ht p ↦ hx_half t ht p.1 p.2) hpos
  refine Filter.limsup_le_of_le h_cobdd (eventually_atTop.2 ⟨T, fun t ht ↦ ?_⟩)
  obtain ⟨p, hp⟩ := smSphereDiam_eq_max hN (X := x t)
  have hsq : smSphereDiam hN (x t) ^ 2 < C ^ 2 := by
    rw [hp, norm_sub_sq_sphere (hsol.norm_eq_one t p.1) (hsol.norm_eq_one t p.2)]
    have hp' : hLevel < ⟪x t p.1, x t p.2⟫_ℝ := hT t ht p
    linarith
  exact ((sq_lt_sq₀ (smSphereDiam_nonneg hN (x t)) hC_pos.le).1 hsq).le

private lemma limsup_matDiam_le {N d n : ℕ} (hN : 0 < N) {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hκ_pos : 0 < κ) (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U)
    {B_U : ℝ} (hB_lt2 : B_U < 2)
    (hx_half : ∀ t ≥ 0, ∀ p q, 1 / 2 < ⟪x t p, x t q⟫_ℝ)
    (hU_lt : ∀ t ≥ 0, ∀ p q, ‖U t p - U t q‖ ^ 2 < B_U) :
    Filter.limsup (fun t ↦ smMatDiam hN (U t)) atTop ≤
      8 * smMatDiam hN A / (κ * (2 - B_U)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let dA : ℝ := 8 * smMatDiam hN A / (κ * (2 - B_U))
  have h2B : 0 < 2 - B_U := by linarith
  have hdA_nn : 0 ≤ dA := div_nonneg (mul_nonneg (by norm_num) (smMatDiam_nonneg hN A))
    (mul_pos hκ_pos h2B).le
  have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ smMatDiam hN (U t)) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun t ↦ smMatDiam_nonneg hN (U t)
  refine le_of_forall_gt_imp_ge_of_dense fun C hC ↦ ?_
  have hC_pos : 0 < C := hdA_nn.trans_lt hC
  by_cases hC_B : Real.sqrt B_U ≤ C
  · refine Filter.limsup_le_of_le h_cobdd (eventually_atTop.2 ⟨0, fun t ht ↦ ?_⟩)
    obtain ⟨p, hp⟩ := smMatDiam_eq_max hN (U := U t)
    have hsq : smMatDiam hN (U t) ^ 2 < B_U := by rw [hp]; exact hU_lt t ht p.1 p.2
    have hB_nn : 0 ≤ B_U := (sq_nonneg (smMatDiam hN (U t))).trans hsq.le
    have hlt_sq : smMatDiam hN (U t) < Real.sqrt B_U :=
      (sq_lt_sq₀ (smMatDiam_nonneg hN (U t)) (Real.sqrt_nonneg B_U)).1
        (hsq.trans_eq (Real.sq_sqrt hB_nn).symm)
    exact hlt_sq.le.trans hC_B
  · push Not at hC_B
    let cSq : ℝ := C ^ 2
    have hc_sub : 0 < (κ * (2 - B_U) / 4) * C - 2 * smMatDiam hN A := by
      have h1 : 8 * smMatDiam hN A < C * (κ * (2 - B_U)) :=
        (div_lt_iff₀ (mul_pos hκ_pos h2B)).1 hC
      linarith
    let δ : ℝ := C * ((κ * (2 - B_U) / 4) * C - 2 * smMatDiam hN A)
    have hδ : 0 < δ := mul_pos hC_pos hc_sub
    let f : Fin N × Fin N → ℝ → ℝ := fun p t ↦ ‖U t p.1 - U t p.2‖ ^ 2
    let f' : Fin N × Fin N → ℝ → ℝ := fun p t ↦
      -2 * (U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace -
        (κ / (N : ℝ)) * ∑ k : Fin N,
          (⟪x t p.1, x t k⟫_ℝ *
              (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)).trace +
           ⟪x t p.2, x t k⟫_ℝ *
              (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)).trace)
    have hcont : ∀ p, ContinuousOn (f p) (Ici 0) := fun p ↦ by
      have hUc : ∀ k, Continuous (fun s ↦ U s k) := fun k ↦
        continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_U s k).continuousAt
      exact ((((hUc p.1).sub (hUc p.2)).norm).pow 2).continuousOn
    have hderiv : ∀ p, ∀ t > 0, HasDerivAt (f p) (f' p t) t := fun p t _ ↦
      hasDerivAt_norm_sub_sq_mat_sphereMatrix hsol t p.1 p.2
    have hneg : ∀ t > 0, ∀ p : Fin N × Fin N, cSq ≤ f p t →
        f p t = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ f q t) → f' p t ≤ -δ := by
      intro t ht p hge hmax
      have hmax_pq : ∀ r s, ‖U t r - U t s‖ ^ 2 ≤ ‖U t p.1 - U t p.2‖ ^ 2 := fun r s ↦ by
        change f (r, s) t ≤ f p t
        rw [hmax]
        exact Finset.le_sup' (fun q ↦ f q t) (Finset.mem_univ (r, s))
      have hUO : ∀ k, U t k ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun k ↦
        hsol.mem_orthogonalGroup t k
      have h_le2 : ‖U t p.1 - U t p.2‖ ^ 2 ≤ 2 :=
        (hU_lt t ht.le p.1 p.2).le.trans hB_lt2.le
      have hcpl := mat_haRyoo_coupling_le hκ_pos.le hN (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun r s ↦ (hx_half t ht.le r s).le) hUO h_le2 hmax_pq
      have hU_B : ‖U t p.1 - U t p.2‖ ^ 2 ≤ B_U := (hU_lt t ht.le p.1 p.2).le
      have hcpl2 : -(κ * (1 / 2) / 2) * (2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖ ^ 2 ≤
          -(κ * (2 - B_U) / 4) * ‖U t p.1 - U t p.2‖ ^ 2 := by
        have h1 : 2 - B_U ≤ 2 - ‖U t p.1 - U t p.2‖ ^ 2 := by linarith
        have h2 : 0 ≤ κ * (1 / 2) / 2 := by positivity
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
          (sq_nonneg ‖U t p.1 - U t p.2‖)
        nlinarith
      have hA_skew : (A p.1 - A p.2)ᵀ = -(A p.1 - A p.2) := by
        rw [Matrix.transpose_sub, hsol.skew_A p.1, hsol.skew_A p.2]; abel
      have hfree_abs := abs_trace_mul_skew_le (U t p.1 * (U t p.2)ᵀ) hA_skew
      have hp2_orth : U t p.2 * (U t p.2)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hUO p.2)
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U t p.1) hp2_orth] at hfree_abs
      have hfree_le : -2 * (U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace ≤
          2 * ‖U t p.1 - U t p.2‖ * smMatDiam hN A := by
        have h1 : -(U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace ≤
            |(U t p.1 * (U t p.2)ᵀ * (A p.1 - A p.2)).trace| := neg_le_abs _
        have h2 : ‖U t p.1 - U t p.2‖ * ‖A p.1 - A p.2‖ ≤
            ‖U t p.1 - U t p.2‖ * smMatDiam hN A :=
          mul_le_mul_of_nonneg_left (le_smMatDiam hN A p.1 p.2) (norm_nonneg _)
        linarith
      have hC_le_norm : C ≤ ‖U t p.1 - U t p.2‖ :=
        (sq_le_sq₀ hC_pos.le (norm_nonneg _)).1 (by simpa [cSq, f] using hge)
      have hmono : δ ≤ (κ * (2 - B_U) / 4) * ‖U t p.1 - U t p.2‖ ^ 2 -
          2 * ‖U t p.1 - U t p.2‖ * smMatDiam hN A := by
        have hlin : (κ * (2 - B_U) / 4) * C - 2 * smMatDiam hN A ≤
            (κ * (2 - B_U) / 4) * ‖U t p.1 - U t p.2‖ - 2 * smMatDiam hN A := by
          have hpos' : 0 ≤ κ * (2 - B_U) / 4 := by positivity
          nlinarith
        have h1 : δ ≤ ‖U t p.1 - U t p.2‖ * ((κ * (2 - B_U) / 4) * ‖U t p.1 - U t p.2‖ -
            2 * smMatDiam hN A) :=
          mul_le_mul hC_le_norm hlin hc_sub.le (norm_nonneg _)
        linarith
      dsimp [f']; linarith
    obtain ⟨T, -, hT⟩ := exists_forall_lt_of_hasDerivAt_at_max_neg hδ hcont hderiv
      (fun t ht p ↦ hU_lt t ht p.1 p.2) hneg
    refine Filter.limsup_le_of_le h_cobdd (eventually_atTop.2 ⟨T, fun t ht ↦ ?_⟩)
    obtain ⟨p, hp⟩ := smMatDiam_eq_max hN (U := U t)
    have hsq : smMatDiam hN (U t) ^ 2 < C ^ 2 := by rw [hp]; exact hT t ht p
    exact ((sq_lt_sq₀ (smMatDiam_nonneg hN (U t)) hC_pos.le).1 hsq).le

/-- **Repaired fixed-`κ` heterogeneous invariant-region and asymptotic bound**:
under `1 / 2 < A(X^0)`, `D(U^0) < √2`, and the corrected `max` coupling thresholds
`8 D(Ω) < κ γ_U` and `8 D(A) < κ (2 - B_U) √B_U` where `B_U := (D(U^0)^2 + 2) / 2` and
`γ_U := n - B_U / 2`, the region `{1/2 < A(X), D(U)^2 < B_U, γ_U < A(U)}` is positively
invariant and both diameters satisfy explicit finite-time trapping `limsup` bounds. -/
theorem sphereMatrix_heterogeneous_asymptotic_bound {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 1 / 2 < smSphereAlign hN x₀) (hU₀ : smMatDiam hN U₀ < Real.sqrt 2)
    (hκ_Ω : 8 * smMatDiam hN Ω < κ * ((n : ℝ) - ((smMatDiam hN U₀ ^ 2 + 2) / 2) / 2))
    (hκ_A : 8 * smMatDiam hN A <
      κ * (2 - (smMatDiam hN U₀ ^ 2 + 2) / 2) * Real.sqrt ((smMatDiam hN U₀ ^ 2 + 2) / 2))
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) :
    let B_U := (smMatDiam hN U₀ ^ 2 + 2) / 2
    let γ_U := (n : ℝ) - B_U / 2
    (∀ t ≥ 0, 1 / 2 < smSphereAlign hN (x t) ∧ smMatDiam hN (U t) ^ 2 < B_U ∧
      γ_U < smMatAlign hN (U t)) ∧
    Filter.limsup (fun t ↦ smSphereDiam hN (x t)) atTop ≤
      min (8 * smMatDiam hN Ω / (κ * γ_U))
        (Real.sqrt (1 - Real.sqrt (1 - 8 * smMatDiam hN Ω / (κ * γ_U)))) ∧
    Filter.limsup (fun t ↦ smMatDiam hN (U t)) atTop ≤ 8 * smMatDiam hN A / (κ * (2 - B_U)) := by
  intro B_U γ_U
  have hU₀_sq : smMatDiam hN U₀ ^ 2 < 2 := smMatDiam_sq_lt_two hN hU₀
  have hB_lt2 : B_U < 2 := by dsimp [B_U]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ_pos : 0 < γ_U := by dsimp [γ_U]; linarith
  have hκγ : 0 < κ * γ_U :=
    (mul_nonneg (by norm_num) (smMatDiam_nonneg hN Ω)).trans_lt hκ_Ω
  have hκ_pos : 0 < κ := (mul_pos_iff_of_pos_right hγ_pos).1 hκγ
  have hinv := sphereMatrix_joint_invariant hN hn hx₀ hU₀ hκ_Ω hκ_A hsol
  refine ⟨fun t ht ↦ (hinv t ht).2.2, le_min ?_ ?_, ?_⟩
  · exact limsup_sphereDiam_le_linear hN hn hκ_pos hsol hγ_pos
      (fun t ht ↦ (hinv t ht).1) (fun t ht ↦ (hinv t ht).2.2.2.2)
  · exact limsup_sphereDiam_le_sqrt hN hn hκ_pos hsol hγ_pos hκ_Ω
      (fun t ht ↦ (hinv t ht).1) (fun t ht ↦ (hinv t ht).2.2.2.2)
  · exact limsup_matDiam_le hN hκ_pos hsol hB_lt2
      (fun t ht ↦ (hinv t ht).1) (fun t ht ↦ (hinv t ht).2.1)

/-- **Repaired Theorem 6.2**: if `1 / 2 < smSphereAlign hN x₀`,
`smMatDiam hN U₀ < Real.sqrt 2`, and `(x κ, U κ)` solves `\eqref{F-3}` for all sufficiently
large `κ`, then the heterogeneous ensemble exhibits practical aggregation
`ExhibitsPracticalAggregation hN x U`. -/
theorem sphereMatrix_practical_aggregation_heterogeneous {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {U : ℝ → ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 1 / 2 < smSphereAlign hN x₀) (hU₀ : smMatDiam hN U₀ < Real.sqrt 2)
    (hsol : ∀ᶠ κ in atTop, IsSphereMatrixSol κ Ω A x₀ U₀ (x κ) (U κ)) :
    ExhibitsPracticalAggregation hN x U := by
  rw [exhibitsPracticalAggregation_iff]
  let B_U : ℝ := (smMatDiam hN U₀ ^ 2 + 2) / 2
  let γ_U : ℝ := (n : ℝ) - B_U / 2
  have hU₀_sq : smMatDiam hN U₀ ^ 2 < 2 := smMatDiam_sq_lt_two hN hU₀
  have hB_ge1 : 1 ≤ B_U := by dsimp [B_U]; linarith [sq_nonneg (smMatDiam hN U₀)]
  have hB_lt2 : B_U < 2 := by dsimp [B_U]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ_pos : 0 < γ_U := by dsimp [γ_U]; linarith
  have h2B_pos : 0 < 2 - B_U := by linarith
  have hB_sq_pos : 0 < Real.sqrt B_U := Real.sqrt_pos.2 (by linarith)
  let κ₁ : ℝ := (8 * smMatDiam hN Ω + 1) / γ_U
  let κ₂ : ℝ := (8 * smMatDiam hN A + 1) / ((2 - B_U) * Real.sqrt B_U)
  let bnd : ℝ → ℝ := fun κ ↦ 8 * smMatDiam hN Ω / (κ * γ_U) + 8 * smMatDiam hN A / (κ * (2 - B_U))
  have hbnd_lim : Tendsto bnd atTop (𝓝 0) := by
    have h1 : Tendsto (fun κ ↦ (8 * smMatDiam hN Ω) * (κ * γ_U)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 8 * smMatDiam hN Ω)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hγ_pos))
    have h2 : Tendsto (fun κ ↦ (8 * smMatDiam hN A) * (κ * (2 - B_U))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 8 * smMatDiam hN A)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const h2B_pos))
    simpa [bnd, div_eq_mul_inv] using h1.add h2
  have h_ev : ∀ᶠ κ in atTop,
      0 ≤ Filter.limsup (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖) atTop ∧
      Filter.limsup (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.2 - U κ t p.1‖) atTop ≤ bnd κ := by
    refine (hsol.and (eventually_ge_atTop (max κ₁ κ₂))).mono fun κ ⟨hk_sol, hk_ge⟩ ↦ ?_
    have hκ_Ω : 8 * smMatDiam hN Ω < κ * γ_U := by
      have hk1 : κ₁ ≤ κ := (le_max_left κ₁ κ₂).trans hk_ge
      have hmul := (div_le_iff₀ hγ_pos).1 hk1
      linarith
    have hκ_A : 8 * smMatDiam hN A < κ * (2 - B_U) * Real.sqrt B_U := by
      have hk2 : κ₂ ≤ κ := (le_max_right κ₁ κ₂).trans hk_ge
      have hmul := (div_le_iff₀ (mul_pos h2B_pos hB_sq_pos)).1 hk2
      linarith
    obtain ⟨hbound_inv, hbound_x, hbound_U⟩ :=
      sphereMatrix_heterogeneous_asymptotic_bound hN hn hx₀ hU₀ hκ_Ω hκ_A hk_sol
    have hsup_bdd : atTop.IsBoundedUnder (· ≤ ·)
        (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
          ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
          fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖) := by
      refine Filter.isBoundedUnder_of_eventually_le (a := 2 + 2 * Real.sqrt n) (eventually_atTop.2
        ⟨0, fun t _ ↦ Finset.sup'_le _ _ fun p _ ↦ add_le_add ?_ ?_⟩)
      · calc ‖x κ t p.1 - x κ t p.2‖ ≤ ‖x κ t p.1‖ + ‖x κ t p.2‖ := norm_sub_le _ _
          _ = 2 := by rw [hk_sol.norm_eq_one t p.1, hk_sol.norm_eq_one t p.2]; norm_num
      · have hO : ∀ j, ‖U κ t j‖ = Real.sqrt n := fun j ↦ by
          have hsq : ‖U κ t j‖ ^ 2 = (n : ℝ) := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
              Matrix.conjTranspose_eq_transpose_of_trivial,
              (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hk_sol.mem_orthogonalGroup t j),
              Matrix.trace_one, Fintype.card_fin]
          exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
            (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg n)).symm)
        calc ‖U κ t p.1 - U κ t p.2‖ ≤ ‖U κ t p.1‖ + ‖U κ t p.2‖ := norm_sub_le _ _
          _ = 2 * Real.sqrt n := by rw [hO p.1, hO p.2]; ring
    have hx_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ smSphereDiam hN (x κ t)) :=
      Filter.isBoundedUnder_of_eventually_le (a := 2) (eventually_atTop.2 ⟨0, fun t _ ↦ by
        rw [smSphereDiam_def]
        refine Finset.sup'_le _ _ fun p _ ↦ (norm_sub_le _ _).trans ?_
        rw [hk_sol.norm_eq_one t p.1, hk_sol.norm_eq_one t p.2]; norm_num⟩)
    have hU_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ smMatDiam hN (U κ t)) :=
      Filter.isBoundedUnder_of_eventually_le (a := Real.sqrt 2)
        (eventually_atTop.2 ⟨0, fun t ht ↦ by
        have hsq := (hbound_inv t ht).2.1
        exact (sq_le_sq₀ (smMatDiam_nonneg hN (U κ t)) (Real.sqrt_nonneg 2)).1
          (by linarith [Real.sq_sqrt zero_le_two])⟩)
    have hge0 : 0 ≤ Filter.limsup (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖) atTop :=
      Filter.le_limsup_of_frequently_le (Eventually.frequently (eventually_atTop.2 ⟨0, fun t _ ↦
        (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
          (Finset.le_sup' (f := fun p : Fin N × Fin N ↦
            ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖)
            (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))⟩)) hsup_bdd
    have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·)
        (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
          ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
          fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.2 - U κ t p.1‖) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun t ↦
        (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
          (Finset.le_sup' (f := fun p : Fin N × Fin N ↦
            ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.2 - U κ t p.1‖)
            (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
    have hle_bnd : Filter.limsup (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.2 - U κ t p.1‖) atTop ≤ bnd κ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hx_ev : ∀ᶠ t in atTop, smSphereDiam hN (x κ t) <
          8 * smMatDiam hN Ω / (κ * γ_U) + ε / 2 :=
        Filter.eventually_lt_of_limsup_lt
          (lt_of_le_of_lt (le_trans hbound_x (min_le_left _ _))
            (lt_add_of_pos_right _ (half_pos hε)))
          hx_bdd
      have hU_ev : ∀ᶠ t in atTop, smMatDiam hN (U κ t) <
          8 * smMatDiam hN A / (κ * (2 - B_U)) + ε / 2 :=
        Filter.eventually_lt_of_limsup_lt
          (lt_of_le_of_lt hbound_U (lt_add_of_pos_right _ (half_pos hε))) hU_bdd
      refine Filter.limsup_le_of_le h_cobdd ((hx_ev.and hU_ev).mono fun t ⟨hxt, hUt⟩ ↦ ?_)
      refine Finset.sup'_le _ _ fun p _ ↦ ?_
      have hxp := (le_smSphereDiam hN (x κ t) p.1 p.2).trans hxt.le
      have hUp := (le_smMatDiam hN (U κ t) p.2 p.1).trans hUt.le
      dsimp [bnd]; linarith
    exact ⟨hge0, hle_bnd⟩
  have hnorm_sym : ∀ κ t,
      ((Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖) =
      ((Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.2 - U κ t p.1‖) := fun κ t ↦ by
    refine Finset.sup'_congr ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ rfl fun p _ ↦ ?_
    rw [norm_sub_rev (U κ t p.1) (U κ t p.2)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd_lim ?_ ?_
  · exact h_ev.mono fun κ h ↦ h.1
  · exact h_ev.mono fun κ h ↦ by simpa [hnorm_sym κ] using h.2

end RepairedTheorem62

/-! ### 2. Planar `S¹ × SO(2)` Helpers and Counterexamples to Literal Theorem 6.2 -/

section Counterexamples

private def smSkewJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

private lemma smSkewJ2_apply (i j : Fin 2) :
    smSkewJ2 i j = match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := rfl

private lemma smSkewJ2_transpose : smSkewJ2ᵀ = -smSkewJ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smSkewJ2_apply]

private def smRot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

private lemma smRot2_apply (θ : ℝ) (i j : Fin 2) :
    smRot2 θ i j = match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ := rfl

private lemma smRot2_mem_so2 (θ : ℝ) : smRot2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simp [smRot2_apply, Real.cos_sq_add_sin_sq]

private def smVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ match k with | 0 => a | 1 => b)

private lemma smVec2_apply (a b : ℝ) (k : Fin 2) :
    smVec2 a b k = match k with | 0 => a | 1 => b := rfl

private lemma smVec2_norm_sq (a b : ℝ) : ‖smVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [smVec2_apply, sq]

private lemma smSkewJ2_toEuclideanLin_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    smSkewJ2.toEuclideanLin v i = match i with | 0 => -v 1 | 1 => v 0 := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smSkewJ2_apply]
  fin_cases i <;> simp

private lemma smSkewJ2_toEuclideanLin_sq (v : EuclideanSpace ℝ (Fin 2)) :
    smSkewJ2.toEuclideanLin (smSkewJ2.toEuclideanLin v) = -v := by
  ext i; fin_cases i <;> simp [smSkewJ2_toEuclideanLin_apply]

private lemma smSkewJ2_inner_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪smSkewJ2.toEuclideanLin v, v⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp [smSkewJ2_toEuclideanLin_apply]; ring

private lemma smSkewJ2_inner_both (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪smSkewJ2.toEuclideanLin v, smSkewJ2.toEuclideanLin w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [smSkewJ2_toEuclideanLin_apply]; ring

private lemma smSkewJ2_inner_right (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, smSkewJ2.toEuclideanLin w⟫_ℝ = -⟪smSkewJ2.toEuclideanLin v, w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [smSkewJ2_toEuclideanLin_apply]

private lemma smSkewJ2_lagrange (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ ^ 2 + ⟪smSkewJ2.toEuclideanLin v, w⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [smSkewJ2_toEuclideanLin_apply]; ring

private lemma smSkewJ2_norm : ‖smSkewJ2‖ = Real.sqrt 2 := by
  have hsq : ‖smSkewJ2‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [smSkewJ2_apply]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1
    (hsq.trans (Real.sq_sqrt zero_le_two).symm)

private lemma smMatDiam_fin2 {n : ℕ} (M : Fin 2 → Matrix (Fin n) (Fin n) ℝ) :
    smMatDiam (by decide : 0 < 2) M = ‖M 0 - M 1‖ := by
  rw [smMatDiam_def]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_)
    (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 ↦ ‖M q.1 - M q.2‖)
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [norm_sub_rev]

private lemma smSphereAlign_fin2 {d : ℕ} {X : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ j, ‖X j‖ = 1) : smSphereAlign (by decide : 0 < 2) X = ⟪X 0, X 1⟫_ℝ := by
  rw [smSphereAlign_def]
  refine le_antisymm
    (Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ ⟪X p.1, X p.2⟫_ℝ)
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
    (Finset.le_inf' _ _ fun p _ ↦ ?_)
  have h01 : ⟪X 0, X 1⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans (by rw [hX 0, hX 1, mul_one])
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change ⟪X 0, X 1⟫_ℝ ≤ ⟪X 0, X 0⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hX 0, one_pow]; exact h01
  · exact le_rfl
  · change ⟪X 0, X 1⟫_ℝ ≤ ⟪X 1, X 0⟫_ℝ
    rw [real_inner_comm]
  · change ⟪X 0, X 1⟫_ℝ ≤ ⟪X 1, X 1⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hX 1, one_pow]; exact h01

private lemma smMatAlign_fin2 {n : ℕ} {U : Fin 2 → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ j, U j ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    smMatAlign (by decide : 0 < 2) U = (U 0 * (U 1)ᵀ).trace := by
  rw [smMatAlign_def]
  have htr_sym : (U 1 * (U 0)ᵀ).trace = (U 0 * (U 1)ᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hle_n : (U 0 * (U 1)ᵀ).trace ≤ (n : ℝ) := by
    have hsq := norm_sub_sq_mat_SO (hU 0) (hU 1)
    linarith [sq_nonneg ‖U 0 - U 1‖]
  have hdiag : ∀ k, (U k * (U k)ᵀ).trace = (n : ℝ) := fun k ↦ by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hU k), Matrix.trace_one, Fintype.card_fin]
  refine le_antisymm
    (Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ (U p.1 * (U p.2)ᵀ).trace)
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
    (Finset.le_inf' _ _ fun p _ ↦ ?_)
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change (U 0 * (U 1)ᵀ).trace ≤ (U 0 * (U 0)ᵀ).trace
    rw [hdiag 0]; exact hle_n
  · exact le_rfl
  · change (U 0 * (U 1)ᵀ).trace ≤ (U 1 * (U 0)ᵀ).trace
    rw [htr_sym]
  · change (U 0 * (U 1)ᵀ).trace ≤ (U 1 * (U 1)ᵀ).trace
    rw [hdiag 1]; exact hle_n

private lemma cos_ge_one_sub_sq_div_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ 2 * Real.pi) :
    1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith
  rw [hcos]; linarith

/-- **Counterexample 1 to literal Theorem 6.2 (`min` vs `max` in `\eqref{F-16-1}`)**:
with `N = 2, d = 2, n = 2, κ = 1`, `x₀ = ![e₀, e₀]`, `U₀ = ![1, 1]`,
`A = ![(1 / 100) • J, -(1 / 100) • J]`, and `Ω = ![5 • J, -5 • J]`, every literal hypothesis of
`\eqref{F-16-1}` (with `min`) and `\eqref{F-16}` holds, yet `‖x t_m 0 - x t_m 1‖ = 2` on an
unbounded sequence `t_m ≥ m`, giving `Filter.limsup (smSphereDiam (x t)) atTop = 2` and refuting
`limsup D(X) ≤ 1 - √(...)`. -/
theorem t62_min_counterexample :
    ∃ (Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Ω 0 ≠ Ω 1 ∧ A 0 ≠ A 1 ∧
      1 / 2 < smSphereAlign (by decide : 0 < 2) x₀ ∧
      4 * smMatDiam (by decide : 0 < 2) A /
        ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀) < 1 ∧
      smMatDiam (by decide : 0 < 2) U₀ ^ 2 <
        1 + Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) A /
          ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀)) ∧
      min (4 * smMatDiam (by decide : 0 < 2) A / smSphereAlign (by decide : 0 < 2) x₀)
          (8 * smMatDiam (by decide : 0 < 2) Ω / smMatAlign (by decide : 0 < 2) U₀) < (1 : ℝ) ∧
      IsSphereMatrixSol (1 : ℝ) Ω A x₀ U₀ x U ∧
      (∀ m : ℕ, ∃ t ≥ (m : ℝ), ‖x t 0 - x t 1‖ = 2) ∧
      Filter.limsup (fun t ↦ smSphereDiam (by decide : 0 < 2) (x t)) atTop = 2 ∧
      ¬ (Filter.limsup (fun t ↦ smSphereDiam (by decide : 0 < 2) (x t)) atTop ≤
        1 - Real.sqrt (1 - 8 * smMatDiam (by decide : 0 < 2) Ω /
          ((1 : ℝ) * smMatAlign (by decide : 0 < 2) U₀))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := smVec2 1 0
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(5 : ℝ) • smSkewJ2, -(5 : ℝ) • smSkewJ2]
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(1 / 100 : ℝ) • smSkewJ2, -(1 / 100 : ℝ) • smSkewJ2]
  have hΩ_skew : ∀ j, (Ω j)ᵀ = -Ω j := fun j ↦ by
    fin_cases j <;> simp [Ω, smSkewJ2_transpose]
  have hA_skew : ∀ j, (A j)ᵀ = -A j := fun j ↦ by
    fin_cases j <;> simp [A, smSkewJ2_transpose]
  have hx₀_norm : ∀ j, ‖x₀ j‖ = 1 := fun j ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    simp [x₀, e₀, smVec2_norm_sq]
  have hU₀_so : ∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun _ ↦ one_mem _
  obtain ⟨⟨x, U⟩, hsol, -⟩ := existsUnique_sphereMatrixSol (N := 2) (by decide : 0 < 2) (1 : ℝ)
    Ω A hΩ_skew hA_skew hx₀_norm hU₀_so
  dsimp only at hsol
  have hΩ_ne : Ω 0 ≠ Ω 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [Ω, smSkewJ2_apply] at h01
    norm_num at h01
  have hA_ne : A 0 ≠ A 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, smSkewJ2_apply] at h01
    norm_num at h01
  have hx₀_align : smSphereAlign (by decide : 0 < 2) x₀ = 1 := by
    rw [smSphereAlign_fin2 hx₀_norm, real_inner_self_eq_norm_sq, hx₀_norm 0, one_pow]
  have hU₀_diam : smMatDiam (by decide : 0 < 2) U₀ = 0 := by
    rw [smMatDiam_fin2]; simp [U₀]
  have hU₀_align : smMatAlign (by decide : 0 < 2) U₀ = 2 := by
    rw [smMatAlign_fin2 (fun j ↦ (hU₀_so j).1)]
    simp [U₀, Matrix.trace_one, Fintype.card_fin]
  have hA_diam : smMatDiam (by decide : 0 < 2) A = (1 / 50 : ℝ) * Real.sqrt 2 := by
    rw [smMatDiam_fin2]
    have hsub : A 0 - A 1 = (1 / 50 : ℝ) • smSkewJ2 := by
      ext i j
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), smSkewJ2_norm]
  have hA_thr_lt : 4 * smMatDiam (by decide : 0 < 2) A /
      ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀) < 1 := by
    rw [hA_diam, hx₀_align, one_mul, div_one]
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hU₀_cond : smMatDiam (by decide : 0 < 2) U₀ ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) A /
        ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀)) := by
    have hnn := Real.sqrt_nonneg (1 - 4 * smMatDiam (by decide : 0 < 2) A /
      ((1 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀))
    rw [hU₀_diam]
    linarith
  have hmin_lt : min (4 * smMatDiam (by decide : 0 < 2) A / smSphereAlign (by decide : 0 < 2) x₀)
      (8 * smMatDiam (by decide : 0 < 2) Ω / smMatAlign (by decide : 0 < 2) U₀) < (1 : ℝ) :=
    min_lt_iff.2 (Or.inl (by simpa only [one_mul] using hA_thr_lt))
  let c : ℝ → ℝ := fun t ↦ ⟪x t 0, x t 1⟫_ℝ
  let s : ℝ → ℝ := fun t ↦ ⟪smSkewJ2.toEuclideanLin (x t 0), x t 1⟫_ℝ
  let g : ℝ → ℝ := fun t ↦ (U t 0 * (U t 1)ᵀ).trace
  have hx_cont : ∀ j, Continuous (fun t ↦ x t j) := fun j ↦
    continuous_iff_continuousAt.2 fun t ↦ (hsol.hasDerivAt_x t j).continuousAt
  have hU_cont : ∀ j, Continuous (fun t ↦ U t j) := fun j ↦
    continuous_iff_continuousAt.2 fun t ↦ (hsol.hasDerivAt_U t j).continuousAt
  have hc_cont : Continuous c := (hx_cont 0).inner (hx_cont 1)
  let Jclm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    smSkewJ2.toEuclideanLin.toContinuousLinearMap
  have hs_cont : Continuous s := (Jclm.continuous.comp (hx_cont 0)).inner (hx_cont 1)
  have hg_cont : Continuous g :=
    Continuous.matrix_trace ((hU_cont 0).matrix_mul (hU_cont 1).matrix_transpose)
  have hcs_sq : ∀ t, c t ^ 2 + s t ^ 2 = 1 := fun t ↦ by
    dsimp [c, s]
    rw [smSkewJ2_lagrange, hsol.norm_eq_one t 0, hsol.norm_eq_one t 1]; norm_num
  have hc_deriv : ∀ t, HasDerivAt c ((10 + g t * s t) * s t) t := fun t ↦ by
    refine (hasDerivAt_inner_sphereMatrix hsol t 0 1).congr_deriv ?_
    have hfree : ⟪x t 0, (Ω 1 - Ω 0).toEuclideanLin (x t 1)⟫_ℝ = 10 * s t := by
      have hΩ10 : Ω 1 - Ω 0 = (-10 : ℝ) • smSkewJ2 := by
        ext i j
        simp only [Ω, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hΩ10, map_smul, LinearMap.smul_apply, inner_smul_right, smSkewJ2_inner_right]
      dsimp [s]; ring
    have htr00 : (U t 0 * (U t 0)ᵀ).trace = 2 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (hsol.mem_orthogonalGroup t 0),
        Matrix.trace_one, Fintype.card_fin]
      norm_num
    have htr11 : (U t 1 * (U t 1)ᵀ).trace = 2 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (hsol.mem_orthogonalGroup t 1),
        Matrix.trace_one, Fintype.card_fin]
      norm_num
    have htr10 : (U t 1 * (U t 0)ᵀ).trace = g t := by
      dsimp [g]; rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have htr01 : (U t 0 * (U t 1)ᵀ).trace = g t := rfl
    have hx00 : ⟪x t 0, x t 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hsol.norm_eq_one t 0, one_pow]
    have hx11 : ⟪x t 1, x t 1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hsol.norm_eq_one t 1, one_pow]
    have hx01 : ⟪x t 0, x t 1⟫_ℝ = c t := rfl
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, hfree, htr00, htr11, htr10, htr01, hx00, hx11,
      hx01]
    have hsc : 1 - c t ^ 2 = s t ^ 2 := by linarith [hcs_sq t]
    calc 10 * s t + (1 : ℝ) / 2 *
          ((2 * (c t - 1 * c t) + g t * (1 - c t * c t)) +
           (g t * (1 - c t * c t) + 2 * (c t - 1 * c t)))
        = 10 * s t + g t * (1 - c t ^ 2) := by ring
      _ = (10 + g t * s t) * s t := by rw [hsc]; ring
  have hs_deriv : ∀ t, HasDerivAt s (-(10 + g t * s t) * c t) t := fun t ↦ by
    have h0 : HasDerivAt (fun r ↦ Jclm (x r 0))
        (Jclm (sphereMatrixFieldX 1 Ω (x t) (U t) 0)) t :=
      Jclm.hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt_x t 0)
    refine (h0.inner ℝ (hsol.hasDerivAt_x t 1)).congr_deriv ?_
    change ⟪smSkewJ2.toEuclideanLin (x t 0), sphereMatrixFieldX 1 Ω (x t) (U t) 1⟫_ℝ +
        ⟪smSkewJ2.toEuclideanLin (sphereMatrixFieldX 1 Ω (x t) (U t) 0), x t 1⟫_ℝ =
      -(10 + g t * s t) * c t
    rw [sphereMatrixFieldX_def, sphereMatrixFieldX_def]
    simp only [Ω, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Fin.sum_univ_two,
      map_add, map_sub, map_smul, LinearMap.smul_apply, smSkewJ2_toEuclideanLin_sq,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_neg_left, conj_trivial, real_inner_self_eq_norm_sq,
      hsol.norm_eq_one t 0, hsol.norm_eq_one t 1, one_pow, one_smul, sub_self, smul_zero,
      zero_add, add_zero, frobenius_inner_eq_trace_mul_transpose]
    have htr10 : (U t 1 * (U t 0)ᵀ).trace = g t := by
      dsimp [g]; rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have htr01 : (U t 0 * (U t 1)ᵀ).trace = g t := rfl
    have h10 : ⟪x t 1, x t 0⟫_ℝ = c t := real_inner_comm _ _
    have h01 : ⟪x t 0, x t 1⟫_ℝ = c t := rfl
    have hJ11 : ⟪smSkewJ2.toEuclideanLin (x t 1), x t 1⟫_ℝ = 0 := smSkewJ2_inner_self _
    have hJ00 : ⟪smSkewJ2.toEuclideanLin (x t 0), x t 0⟫_ℝ = 0 := smSkewJ2_inner_self _
    have hJJ : ⟪smSkewJ2.toEuclideanLin (x t 0), smSkewJ2.toEuclideanLin (x t 1)⟫_ℝ = c t :=
      smSkewJ2_inner_both _ _
    rw [htr10, htr01, h10, h01, hJ11, hJ00, hJJ]
    dsimp [c, s]; ring
  let ω : ℝ → ℝ := fun t ↦ 10 + g t * s t
  have hω_cont : Continuous ω := continuous_const.add (hg_cont.mul hs_cont)
  let ψ : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, ω r
  have hψ_deriv : ∀ t, HasDerivAt ψ (ω t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable 0 t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
  have hψ0 : ψ 0 = 0 := intervalIntegral.integral_same
  let u₁ : ℝ → ℝ := fun t ↦ c t * Real.cos (ψ t) - s t * Real.sin (ψ t)
  let u₂ : ℝ → ℝ := fun t ↦ c t * Real.sin (ψ t) + s t * Real.cos (ψ t)
  have hu₁_deriv : ∀ t, HasDerivAt u₁ 0 t := fun t ↦ by
    have hd := ((hc_deriv t).mul ((Real.hasDerivAt_cos (ψ t)).comp t (hψ_deriv t))).sub
      ((hs_deriv t).mul ((Real.hasDerivAt_sin (ψ t)).comp t (hψ_deriv t)))
    exact hd.congr_deriv (by dsimp [ω]; ring)
  have hu₂_deriv : ∀ t, HasDerivAt u₂ 0 t := fun t ↦ by
    have hd := ((hc_deriv t).mul ((Real.hasDerivAt_sin (ψ t)).comp t (hψ_deriv t))).add
      ((hs_deriv t).mul ((Real.hasDerivAt_cos (ψ t)).comp t (hψ_deriv t)))
    exact hd.congr_deriv (by dsimp [ω]; ring)
  have hu₁_const := is_const_of_deriv_eq_zero (fun t ↦ (hu₁_deriv t).differentiableAt)
    (fun t ↦ (hu₁_deriv t).deriv)
  have hu₂_const := is_const_of_deriv_eq_zero (fun t ↦ (hu₂_deriv t).differentiableAt)
    (fun t ↦ (hu₂_deriv t).deriv)
  have hc0 : c 0 = 1 := by
    dsimp [c]; rw [hsol.init_x 0, hsol.init_x 1, real_inner_self_eq_norm_sq, hx₀_norm 0, one_pow]
  have hs0 : s 0 = 0 := by
    dsimp [s]; rw [hsol.init_x 0, hsol.init_x 1]; exact smSkewJ2_inner_self _
  have hu₁_eq : ∀ t, u₁ t = 1 := fun t ↦ by
    rw [hu₁_const t 0]; simp [u₁, hc0, hs0, hψ0]
  have hu₂_eq : ∀ t, u₂ t = 0 := fun t ↦ by
    rw [hu₂_const t 0]; simp [u₂, hc0, hs0, hψ0]
  have hc_cos : ∀ t, c t = Real.cos (ψ t) := fun t ↦ by
    have h1 := hu₁_eq t
    have h2 := hu₂_eq t
    have htrig := Real.cos_sq_add_sin_sq (ψ t)
    dsimp [u₁, u₂] at h1 h2
    calc c t = c t * (Real.cos (ψ t) ^ 2 + Real.sin (ψ t) ^ 2) := by rw [htrig, mul_one]
      _ = (c t * Real.cos (ψ t) - s t * Real.sin (ψ t)) * Real.cos (ψ t) +
          (c t * Real.sin (ψ t) + s t * Real.cos (ψ t)) * Real.sin (ψ t) := by ring
      _ = 1 * Real.cos (ψ t) + 0 * Real.sin (ψ t) := by rw [h1, h2]
      _ = Real.cos (ψ t) := by ring
  have hg_abs : ∀ t, |g t| ≤ 2 := fun t ↦ by
    have hg_eq : g t = ⟪U t 0, U t 1⟫_ℝ := (frobenius_inner_eq_trace_mul_transpose _ _).symm
    have hO : ∀ j, ‖U t j‖ = Real.sqrt 2 := fun j ↦ by
      have hsq : ‖U t j‖ ^ 2 = (2 : ℝ) := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial,
          (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 (hsol.mem_orthogonalGroup t j),
          Matrix.trace_one, Fintype.card_fin]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1
        (hsq.trans (Real.sq_sqrt zero_le_two).symm)
    rw [hg_eq]
    calc |⟪U t 0, U t 1⟫_ℝ| ≤ ‖U t 0‖ * ‖U t 1‖ := abs_real_inner_le_norm _ _
      _ = Real.sqrt 2 * Real.sqrt 2 := by rw [hO 0, hO 1]
      _ = 2 := Real.mul_self_sqrt zero_le_two
  have hs_abs : ∀ t, |s t| ≤ 1 := fun t ↦ by
    have hsq : s t ^ 2 ≤ 1 ^ 2 := by linarith [hcs_sq t, sq_nonneg (c t)]
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq zero_le_one)
  have hω_bounds : ∀ t, 8 ≤ ω t ∧ ω t ≤ 12 := fun t ↦ by
    have hprod : |g t * s t| ≤ 2 := by
      rw [abs_mul]
      calc |g t| * |s t| ≤ 2 * 1 := mul_le_mul (hg_abs t) (hs_abs t) (abs_nonneg _) (by norm_num)
        _ = 2 := by ring
    have h := abs_le.1 hprod
    dsimp [ω]; constructor <;> linarith
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (hψ_deriv t).continuousAt
  have hψ_bounds : ∀ t ≥ 0, 8 * t ≤ ψ t ∧ ψ t ≤ 12 * t := fun t ht ↦ by
    have h1 : (∫ _ in (0 : ℝ)..t, (8 : ℝ)) ≤ ψ t :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hω_cont.intervalIntegrable 0 t) (fun r _ ↦ (hω_bounds r).1)
    have h2 : ψ t ≤ ∫ _ in (0 : ℝ)..t, (12 : ℝ) :=
      intervalIntegral.integral_mono_on ht (hω_cont.intervalIntegrable 0 t)
        intervalIntegrable_const (fun r _ ↦ (hω_bounds r).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hseq : ∀ m : ℕ, ∃ t ≥ (m : ℝ), ‖x t 0 - x t 1‖ = 2 := fun m ↦ by
    let target : ℝ := (2 * (4 * (m : ℝ)) + 1) * Real.pi
    let T : ℝ := target / 8 + 1
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have hT_gt_m : (m : ℝ) < T := by dsimp [T, target]; nlinarith
    have hm_lt_target : ψ (m : ℝ) < target := by
      have h1 := (hψ_bounds m hm0).2
      dsimp [target]; nlinarith
    have htarget_lt_T : target < ψ T := by
      have h1 := (hψ_bounds T (by dsimp [T, target]; positivity)).1
      dsimp only [T] at h1; linarith
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hT_gt_m.le hψ_cont.continuousOn
      ⟨hm_lt_target.le, htarget_lt_T.le⟩
    have hcos_neg1 : Real.cos (ψ t) = -1 := by
      rw [ht_eq]
      have h1 : (2 * (4 * (m : ℝ)) + 1) * Real.pi = Real.pi + (4 * m : ℕ) * (2 * Real.pi) := by
        push_cast; ring
      dsimp only [target]
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hnorm2 : ‖x t 0 - x t 1‖ = 2 := by
      have hsq := norm_sub_sq_sphere (hsol.norm_eq_one t 0) (hsol.norm_eq_one t 1)
      have hc' : ⟪x t 0, x t 1⟫_ℝ = -1 := by simpa [c] using (hc_cos t).trans hcos_neg1
      rw [hc'] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).1 (by linarith)
    exact ⟨t, ht_mem.1, hnorm2⟩
  have hlimsup_eq2 : Filter.limsup (fun t ↦ smSphereDiam (by decide : 0 < 2) (x t)) atTop = 2 := by
    have hle2 : ∀ t, smSphereDiam (by decide : 0 < 2) (x t) ≤ 2 := fun t ↦ by
      rw [smSphereDiam_def]
      refine Finset.sup'_le _ _ fun p _ ↦ (norm_sub_le _ _).trans ?_
      rw [hsol.norm_eq_one t p.1, hsol.norm_eq_one t p.2]; norm_num
    have h_bdd : atTop.IsBoundedUnder (· ≤ ·)
        (fun t ↦ smSphereDiam (by decide : 0 < 2) (x t)) :=
      Filter.isBoundedUnder_of_eventually_le (a := 2) (Eventually.of_forall hle2)
    have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·)
        (fun t ↦ smSphereDiam (by decide : 0 < 2) (x t)) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun t ↦
        smSphereDiam_nonneg (by decide : 0 < 2) (x t)
    have hfreq : ∃ᶠ t in atTop, (2 : ℝ) ≤ smSphereDiam (by decide : 0 < 2) (x t) := by
      rw [Filter.frequently_atTop]
      intro a
      obtain ⟨m, hm⟩ := exists_nat_ge a
      obtain ⟨t, htm, ht2⟩ := hseq m
      exact ⟨t, hm.trans htm, ht2 ▸ le_smSphereDiam (by decide : 0 < 2) (x t) 0 1⟩
    exact le_antisymm (Filter.limsup_le_of_le h_cobdd (Eventually.of_forall hle2))
      (Filter.le_limsup_of_frequently_le hfreq h_bdd)
  have hnot_le : ¬ (Filter.limsup (fun t ↦ smSphereDiam (by decide : 0 < 2) (x t)) atTop ≤
      1 - Real.sqrt (1 - 8 * smMatDiam (by decide : 0 < 2) Ω /
        ((1 : ℝ) * smMatAlign (by decide : 0 < 2) U₀))) := by
    rw [hlimsup_eq2]
    linarith [Real.sqrt_nonneg (1 - 8 * smMatDiam (by decide : 0 < 2) Ω /
      ((1 : ℝ) * smMatAlign (by decide : 0 < 2) U₀))]
  exact ⟨Ω, A, x₀, U₀, x, U, hΩ_ne, hA_ne, by rw [hx₀_align]; norm_num, hA_thr_lt, hU₀_cond,
    hmin_lt, hsol, hseq, hlimsup_eq2, hnot_le⟩

private def t62WitX0 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![smVec2 1 0, smVec2 (Real.cos (1 / 100)) (Real.sin (1 / 100))]

private def t62WitU0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, smRot2 (1 / 4)]

private def t62WitOmega : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![-(1 / 2 : ℝ) • smSkewJ2, (1 / 2 : ℝ) • smSkewJ2]

private def t62WitA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, (1 / 100 : ℝ) • smSkewJ2]

private lemma t62_witness_data_props :
    (∀ j, (t62WitOmega j)ᵀ = -t62WitOmega j) ∧ (∀ j, (t62WitA j)ᵀ = -t62WitA j) ∧
    (∀ j, ‖t62WitX0 j‖ = 1) ∧
    (∀ j, t62WitU0 j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
    t62WitOmega 0 ≠ t62WitOmega 1 ∧ t62WitA 0 ≠ t62WitA 1 ∧
    t62WitX0 0 ≠ t62WitX0 1 ∧ t62WitU0 0 ≠ t62WitU0 1 ∧
    ⟪t62WitX0 0, t62WitX0 1⟫_ℝ = Real.cos (1 / 100) ∧
    19999 / 20000 ≤ Real.cos (1 / 100) ∧ 31 / 32 ≤ Real.cos (1 / 4) ∧
    (t62WitU0 0 * (t62WitU0 1)ᵀ).trace = 2 * Real.cos (1 / 4) ∧
    1 / 2 < smSphereAlign (by decide : 0 < 2) t62WitX0 ∧
    smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 ≤ 1 / 8 ∧
    smMatDiam (by decide : 0 < 2) t62WitU0 < Real.sqrt 2 ∧
    smMatDiam (by decide : 0 < 2) t62WitOmega = Real.sqrt 2 ∧
    smMatDiam (by decide : 0 < 2) t62WitA = (1 / 100 : ℝ) * Real.sqrt 2 := by
  have hΩ_skew : ∀ j, (t62WitOmega j)ᵀ = -t62WitOmega j := fun j ↦ by
    fin_cases j <;> simp [t62WitOmega, smSkewJ2_transpose]
  have hA_skew : ∀ j, (t62WitA j)ᵀ = -t62WitA j := fun j ↦ by
    fin_cases j <;> simp [t62WitA, smSkewJ2_transpose]
  have hx₀_norm : ∀ j, ‖t62WitX0 j‖ = 1 := fun j ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    fin_cases j
    · simp [t62WitX0, smVec2_norm_sq]
    · simp [t62WitX0, smVec2_norm_sq, Real.cos_sq_add_sin_sq]
  have hU₀_so : ∀ j, t62WitU0 j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j
    · exact one_mem _
    · exact smRot2_mem_so2 (1 / 4)
  have hΩ_ne : t62WitOmega 0 ≠ t62WitOmega 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [t62WitOmega, smSkewJ2_apply] at h01
    norm_num at h01
  have hA_ne : t62WitA 0 ≠ t62WitA 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [t62WitA, smSkewJ2_apply] at h01
  have hx₀_ne : t62WitX0 0 ≠ t62WitX0 1 := fun h ↦ by
    have h1 := congrArg (fun v ↦ v 1) h
    simp [t62WitX0, smVec2_apply] at h1
    have hsin : 0 < Real.sin (1 / 100) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  have hU₀_ne : t62WitU0 0 ≠ t62WitU0 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [t62WitU0, smRot2_apply] at h01
    have hsin : 0 < Real.sin (1 / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  have hx₀_inner : ⟪t62WitX0 0, t62WitX0 1⟫_ℝ = Real.cos (1 / 100) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [t62WitX0, smVec2_apply]
  have hcos_α : 19999 / 20000 ≤ Real.cos (1 / 100) := by
    have h := cos_ge_one_sub_sq_div_two (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (by linarith [Real.two_le_pi])
    linarith
  have hcos_β : 31 / 32 ≤ Real.cos (1 / 4) := by
    have h := cos_ge_one_sub_sq_div_two (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by linarith [Real.two_le_pi])
    linarith
  have hU₀_tr : (t62WitU0 0 * (t62WitU0 1)ᵀ).trace = 2 * Real.cos (1 / 4) := by
    simp [t62WitU0, Matrix.trace, Fin.sum_univ_two, smRot2_apply]; ring
  have hx₀_half : 1 / 2 < smSphereAlign (by decide : 0 < 2) t62WitX0 := by
    rw [smSphereAlign_fin2 hx₀_norm, hx₀_inner]; linarith
  have hU₀_sq : smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 ≤ 1 / 8 := by
    rw [smMatDiam_fin2, norm_sub_sq_mat_SO (hU₀_so 0).1 (hU₀_so 1).1, hU₀_tr]
    push_cast; linarith
  have hU₀_lt : smMatDiam (by decide : 0 < 2) t62WitU0 < Real.sqrt 2 :=
    (sq_lt_sq₀ (smMatDiam_nonneg (by decide : 0 < 2) t62WitU0) (Real.sqrt_nonneg 2)).1
      (by linarith [Real.sq_sqrt zero_le_two])
  have hΩ_diam : smMatDiam (by decide : 0 < 2) t62WitOmega = Real.sqrt 2 := by
    rw [smMatDiam_fin2]
    have hsub : t62WitOmega 0 - t62WitOmega 1 = -smSkewJ2 := by
      ext i j
      simp only [t62WitOmega, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsub, norm_neg, smSkewJ2_norm]
  have hA_diam : smMatDiam (by decide : 0 < 2) t62WitA = (1 / 100 : ℝ) * Real.sqrt 2 := by
    rw [smMatDiam_fin2]
    have hsub : t62WitA 0 - t62WitA 1 = -(1 / 100 : ℝ) • smSkewJ2 := by simp [t62WitA]
    rw [hsub, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), smSkewJ2_norm]
  exact ⟨hΩ_skew, hA_skew, hx₀_norm, hU₀_so, hΩ_ne, hA_ne, hx₀_ne, hU₀_ne, hx₀_inner, hcos_α,
    hcos_β, hU₀_tr, hx₀_half, hU₀_sq, hU₀_lt, hΩ_diam, hA_diam⟩

/-- **Counterexample 2 to literal Theorem 6.2 (`main.tex` lines 2200 and 2215)**:
with `N = 2, d = 2, n = 2, κ = 10`, `x₀ = ![(1, 0), (cos(1/100), sin(1/100))]`,
`U₀ = ![1, rot2(1/4)]`, `Ω = ![-(1/2) • J, (1/2) • J]`, and `A = ![0, (1/100) • J]`, ALL literal
and repaired hypotheses of Theorem 6.2 hold, yet both `smSphereAlign` and `smMatDiam` decrease
strictly on `(0, T)` for some `T > 0`. -/
theorem t62_align_decrease_counterexample :
    ∃ (Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Ω 0 ≠ Ω 1 ∧ A 0 ≠ A 1 ∧
      1 / 2 < smSphereAlign (by decide : 0 < 2) x₀ ∧
      smMatDiam (by decide : 0 < 2) U₀ < Real.sqrt 2 ∧
      4 * smMatDiam (by decide : 0 < 2) A /
        ((10 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀) < 1 ∧
      smMatDiam (by decide : 0 < 2) U₀ ^ 2 <
        1 + Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) A /
          ((10 : ℝ) * smSphereAlign (by decide : 0 < 2) x₀)) ∧
      max (4 * smMatDiam (by decide : 0 < 2) A / smSphereAlign (by decide : 0 < 2) x₀)
          (8 * smMatDiam (by decide : 0 < 2) Ω / smMatAlign (by decide : 0 < 2) U₀) < (10 : ℝ) ∧
      8 * smMatDiam (by decide : 0 < 2) Ω <
        (10 : ℝ) * ((2 : ℝ) - ((smMatDiam (by decide : 0 < 2) U₀ ^ 2 + 2) / 2) / 2) ∧
      8 * smMatDiam (by decide : 0 < 2) A <
        (10 : ℝ) * (2 - (smMatDiam (by decide : 0 < 2) U₀ ^ 2 + 2) / 2) *
          Real.sqrt ((smMatDiam (by decide : 0 < 2) U₀ ^ 2 + 2) / 2) ∧
      IsSphereMatrixSol (10 : ℝ) Ω A x₀ U₀ x U ∧
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T,
        smSphereAlign (by decide : 0 < 2) (x t) < smSphereAlign (by decide : 0 < 2) x₀ ∧
        smMatDiam (by decide : 0 < 2) (U t) < smMatDiam (by decide : 0 < 2) U₀ := by
  let α : ℝ := 1 / 100
  let β : ℝ := 1 / 4
  obtain ⟨hΩ_skew, hA_skew, hx₀_norm, hU₀_so, hΩ_ne, hA_ne, -, -, hx₀_inner, hcos_α, hcos_β,
    hU₀_tr, hx₀_half, hU₀_diam_sq_le, hU₀_diam_lt, hΩ_diam, hA_diam⟩ := t62_witness_data_props
  obtain ⟨⟨x, U⟩, hsol, -⟩ := existsUnique_sphereMatrixSol (N := 2) (by decide : 0 < 2) (10 : ℝ)
    t62WitOmega t62WitA hΩ_skew hA_skew hx₀_norm hU₀_so
  dsimp only at hsol
  have hx₀_align : smSphereAlign (by decide : 0 < 2) t62WitX0 = Real.cos α := by
    rw [smSphereAlign_fin2 hx₀_norm, hx₀_inner]
  have hU₀_align : smMatAlign (by decide : 0 < 2) t62WitU0 = 2 * Real.cos β := by
    rw [smMatAlign_fin2 (fun j ↦ (hU₀_so j).1), hU₀_tr]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hA_thr_lt : 4 * smMatDiam (by decide : 0 < 2) t62WitA /
      ((10 : ℝ) * smSphereAlign (by decide : 0 < 2) t62WitX0) < 1 := by
    rw [hA_diam, hx₀_align, div_lt_one (by linarith)]
    linarith
  have hU₀_cond : smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 <
      1 + Real.sqrt (1 - 4 * smMatDiam (by decide : 0 < 2) t62WitA /
        ((10 : ℝ) * smSphereAlign (by decide : 0 < 2) t62WitX0)) := by
    linarith [Real.sqrt_nonneg (1 - 4 * smMatDiam (by decide : 0 < 2) t62WitA /
      ((10 : ℝ) * smSphereAlign (by decide : 0 < 2) t62WitX0))]
  have hmax_lt : max
      (4 * smMatDiam (by decide : 0 < 2) t62WitA / smSphereAlign (by decide : 0 < 2) t62WitX0)
      (8 * smMatDiam (by decide : 0 < 2) t62WitOmega /
        smMatAlign (by decide : 0 < 2) t62WitU0) < (10 : ℝ) := by
    refine max_lt ?_ ?_
    · rw [div_lt_iff₀ (by linarith)]; rw [hA_diam, hx₀_align]; linarith
    · rw [hΩ_diam, hU₀_align, div_lt_iff₀ (by linarith)]; linarith
  have hκ_Ω : 8 * smMatDiam (by decide : 0 < 2) t62WitOmega <
      (10 : ℝ) * ((2 : ℝ) - ((smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) / 2) := by
    rw [hΩ_diam]; linarith
  have hB_ge1 : 1 ≤ (smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2 := by
    linarith [sq_nonneg (smMatDiam (by decide : 0 < 2) t62WitU0)]
  have hsqrtB_ge1 : 1 ≤ Real.sqrt ((smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hB_ge1
  have hκ_A : 8 * smMatDiam (by decide : 0 < 2) t62WitA <
      (10 : ℝ) * (2 - (smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) *
        Real.sqrt ((smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) := by
    rw [hA_diam]
    have h1 : 10 * (2 - (smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) ≥ 15 / 16 := by
      linarith
    have h2 : (15 / 16 : ℝ) * 1 ≤
        10 * (2 - (smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) *
          Real.sqrt ((smMatDiam (by decide : 0 < 2) t62WitU0 ^ 2 + 2) / 2) :=
      mul_le_mul h1 hsqrtB_ge1 zero_le_one (by linarith)
    linarith
  have hx00 : ⟪t62WitX0 0, t62WitX0 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx₀_norm 0, one_pow]
  have hx11 : ⟪t62WitX0 1, t62WitX0 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx₀_norm 1, one_pow]
  have hx₀_0 : x 0 0 = t62WitX0 0 := hsol.init_x 0
  have hx₀_1 : x 0 1 = t62WitX0 1 := hsol.init_x 1
  have hU₀_0 : U 0 0 = t62WitU0 0 := hsol.init_U 0
  have hU₀_1 : U 0 1 = t62WitU0 1 := hsol.init_U 1
  have hd_inner : HasDerivAt (fun s ↦ ⟪x s 0, x s 1⟫_ℝ)
      (-Real.sin α + 20 * Real.cos β * Real.sin α ^ 2) 0 := by
    refine (hasDerivAt_inner_sphereMatrix hsol 0 0 1).congr_deriv ?_
    have hfree : ⟪t62WitX0 0, (t62WitOmega 1 - t62WitOmega 0).toEuclideanLin (t62WitX0 1)⟫_ℝ =
        -Real.sin α := by
      have hΩ10 : t62WitOmega 1 - t62WitOmega 0 = smSkewJ2 := by
        ext i j
        simp only [t62WitOmega, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hΩ10, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp [t62WitX0, smVec2_apply, smSkewJ2_toEuclideanLin_apply, α]
    have htr00 : (t62WitU0 0 * (t62WitU0 0)ᵀ).trace = 2 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (hU₀_so 0).1, Matrix.trace_one,
        Fintype.card_fin]
      norm_num
    have htr11 : (t62WitU0 1 * (t62WitU0 1)ᵀ).trace = 2 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (hU₀_so 1).1, Matrix.trace_one,
        Fintype.card_fin]
      norm_num
    have htr10 : (t62WitU0 1 * (t62WitU0 0)ᵀ).trace = 2 * Real.cos β := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hU₀_tr]
    simp only [Nat.cast_ofNat, Fin.sum_univ_two]
    rw [hx₀_0, hx₀_1, hU₀_0, hU₀_1, hfree, htr00, htr11, htr10, hU₀_tr, hx00, hx11, hx₀_inner]
    have hsin_sq : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by linarith [Real.cos_sq_add_sin_sq α]
    calc -Real.sin α + 10 / 2 * ((2 * (Real.cos α - 1 * Real.cos α) +
          2 * Real.cos β * (1 - Real.cos α * Real.cos α)) +
          (2 * Real.cos β * (1 - Real.cos α * Real.cos α) +
          2 * (Real.cos α - 1 * Real.cos α)))
        = -Real.sin α + 20 * Real.cos β * (1 - Real.cos α ^ 2) := by ring
      _ = -Real.sin α + 20 * Real.cos β * Real.sin α ^ 2 := by rw [hsin_sq]
  have hd_inner_neg : -Real.sin α + 20 * Real.cos β * Real.sin α ^ 2 < 0 := by
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num [α]) (by dsimp [α]; linarith [Real.two_le_pi])
    have hsin_le : Real.sin α ≤ 1 / 100 := Real.sin_le (by norm_num [α])
    have hcos_le : Real.cos β ≤ 1 := Real.cos_le_one β
    have hprod : 20 * Real.cos β * Real.sin α ≤ 1 / 5 := by nlinarith
    nlinarith
  have hd_mat : HasDerivAt (fun s ↦ ‖U s 0 - U s 1‖ ^ 2)
      ((1 / 25 : ℝ) * Real.sin β - 40 * Real.cos α * Real.sin β ^ 2) 0 := by
    refine (hasDerivAt_norm_sub_sq_mat_sphereMatrix hsol 0 0 1).congr_deriv ?_
    have htr_free : (t62WitU0 0 * (t62WitU0 1)ᵀ * (t62WitA 0 - t62WitA 1)).trace =
        -(1 / 50 : ℝ) * Real.sin β := by
      simp [t62WitU0, t62WitA, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, smRot2_apply,
        smSkewJ2_apply, β]
      ring
    have hk0 :
        (t62WitU0 0 * (t62WitU0 1)ᵀ -
          t62WitU0 0 * (t62WitU0 0)ᵀ * (t62WitU0 0 * (t62WitU0 1)ᵀ)).trace = 0 := by
      simp [t62WitU0]
    have hk0' :
        (t62WitU0 0 * (t62WitU0 0)ᵀ -
          t62WitU0 0 * (t62WitU0 1)ᵀ * (t62WitU0 0 * (t62WitU0 1)ᵀ)).trace =
        4 * Real.sin β ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq β
      simp only [t62WitU0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul, Matrix.trace,
        Fin.sum_univ_two, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smRot2_apply, Matrix.one_apply, ↓reduceIte]
      linarith
    have hk1 :
        (t62WitU0 1 * (t62WitU0 1)ᵀ -
          t62WitU0 0 * (t62WitU0 1)ᵀ * (t62WitU0 0 * (t62WitU0 1)ᵀ)).trace =
        4 * Real.sin β ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq β
      simp only [t62WitU0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul, Matrix.trace,
        Fin.sum_univ_two, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smRot2_apply]
      linarith
    have hk1' :
        (t62WitU0 0 * (t62WitU0 1)ᵀ -
          t62WitU0 0 * (t62WitU0 1)ᵀ * (t62WitU0 1 * (t62WitU0 1)ᵀ)).trace = 0 := by
      have ho : t62WitU0 1 * (t62WitU0 1)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 (hU₀_so 1).1
      rw [ho, Matrix.mul_one, sub_self, Matrix.trace_zero]
    have hx10 : ⟪t62WitX0 1, t62WitX0 0⟫_ℝ = Real.cos α := by
      rw [real_inner_comm, hx₀_inner]
    simp only [Nat.cast_ofNat, Fin.sum_univ_two]
    rw [hx₀_0, hx₀_1, hU₀_0, hU₀_1, htr_free, hk0, hk0', hk1, hk1', hx00, hx11, hx10, hx₀_inner]
    ring
  have hd_mat_neg : (1 / 25 : ℝ) * Real.sin β - 40 * Real.cos α * Real.sin β ^ 2 < 0 := by
    have hsin_lb : 1 / 8 ≤ Real.sin β := by
      have hm := Real.mul_le_sin (by norm_num [β] : (0 : ℝ) ≤ β)
        (by dsimp [β]; linarith [Real.two_le_pi])
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have h1 : (1 / 8 : ℝ) ≤ (2 / Real.pi) * β := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        dsimp [β]; linarith
      exact h1.trans hm
    have hsin_pos : 0 < Real.sin β := by linarith
    have hprod : 1 / 25 < 40 * Real.cos α * Real.sin β := by nlinarith
    nlinarith
  have hloc_of_neg : ∀ {f : ℝ → ℝ} {d : ℝ}, HasDerivAt f d 0 → d < 0 →
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, f t < f 0 := fun {f d} hdf hd ↦ by
    have hslope : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.1 hdf).mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
    obtain ⟨T, hT, hTs⟩ := Metric.mem_nhdsWithin_iff.1 (hslope.eventually (Iio_mem_nhds hd))
    refine ⟨T, hT, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball 0 T ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2, ht.1⟩
    have ht_lt : slope f 0 t < 0 := hTs hmem
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht.1, zero_mul] at ht_lt
    linarith
  obtain ⟨T₁, hT₁, h1⟩ := hloc_of_neg hd_inner hd_inner_neg
  obtain ⟨T₂, hT₂, h2⟩ := hloc_of_neg hd_mat hd_mat_neg
  refine ⟨t62WitOmega, t62WitA, t62WitX0, t62WitU0, x, U, hΩ_ne, hA_ne, hx₀_half, hU₀_diam_lt,
    hA_thr_lt, hU₀_cond, hmax_lt, hκ_Ω, hκ_A, hsol, min T₁ T₂, lt_min hT₁ hT₂,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hlt := h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    rw [hsol.init_x 0, hsol.init_x 1, ← smSphereAlign_fin2 hx₀_norm] at hlt
    exact (smSphereAlign_le (by decide : 0 < 2) (x t) 0 1).trans_lt hlt
  · have hlt := h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    rw [hsol.init_U 0, hsol.init_U 1] at hlt
    rw [smMatDiam_fin2 (U t), smMatDiam_fin2 t62WitU0]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hlt

/-- **Non-degenerate heterogeneous intended-domain witness** (`N = 2, d = 2, n = 2`) with
distinct frequencies `Ω 0 ≠ Ω 1`, `A 0 ≠ A 1`, distinct initial states `x₀ 0 ≠ x₀ 1`,
`U₀ 0 ≠ U₀ 1`, initial data inside `{1/2 < A(X^0), D(U^0) < √2}`, and practical aggregation
`ExhibitsPracticalAggregation`. -/
theorem sphereMatrix_practical_aggregation_heterogeneous_witness :
    ∃ (Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (U : ℝ → ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Ω 0 ≠ Ω 1 ∧ A 0 ≠ A 1 ∧ x₀ 0 ≠ x₀ 1 ∧ U₀ 0 ≠ U₀ 1 ∧
      1 / 2 < smSphereAlign (by decide : 0 < 2) x₀ ∧
      smMatDiam (by decide : 0 < 2) U₀ < Real.sqrt 2 ∧
      (∀ κ : ℝ, IsSphereMatrixSol κ Ω A x₀ U₀ (x κ) (U κ)) ∧
      ExhibitsPracticalAggregation (by decide : 0 < 2) x U := by
  obtain ⟨hΩ_skew, hA_skew, hx₀_norm, hU₀_so, hΩ_ne, hA_ne, hx₀_ne, hU₀_ne, -, -, -, -,
    hx₀_half, -, hU₀_lt, -, -⟩ := t62_witness_data_props
  let sol : ∀ κ : ℝ,
      { p : (ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)) × (ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) //
        IsSphereMatrixSol κ t62WitOmega t62WitA t62WitX0 t62WitU0 p.1 p.2 } := fun κ ↦
    let h := existsUnique_sphereMatrixSol (N := 2) (by decide : 0 < 2) κ
      t62WitOmega t62WitA hΩ_skew hA_skew hx₀_norm hU₀_so
    ⟨h.choose, h.choose_spec.1⟩
  let x : ℝ → ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun κ ↦ (sol κ).1.1
  let U : ℝ → ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun κ ↦ (sol κ).1.2
  have hsol : ∀ κ : ℝ, IsSphereMatrixSol κ t62WitOmega t62WitA t62WitX0 t62WitU0 (x κ) (U κ) :=
    fun κ ↦ (sol κ).2
  exact ⟨t62WitOmega, t62WitA, t62WitX0, t62WitU0, x, U, hΩ_ne, hA_ne, hx₀_ne, hU₀_ne,
    hx₀_half, hU₀_lt, hsol,
    sphereMatrix_practical_aggregation_heterogeneous (by decide : 0 < 2) (by decide : 0 < 2)
      hx₀_half hU₀_lt (Eventually.of_forall hsol)⟩

end Counterexamples

end Papers.arxiv_2112_14272

end

end
