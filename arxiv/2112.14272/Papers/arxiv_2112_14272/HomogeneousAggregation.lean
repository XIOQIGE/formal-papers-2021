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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Homogeneous Sphere–Matrix Complete Aggregation

This module formalizes Section 6.1 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`,
`main.tex` lines 2026–2153), establishing positive invariance of
the alignment–diameter region and exponential complete aggregation for the homogeneous
sphere–matrix system `\eqref{F-5}` (`Ω = 0`, `A = 0`).

## Main declarations

- `Papers.arxiv_2112_14272.sphereMatrix_invariant_homogeneous`,
  `Papers.arxiv_2112_14272.sphereMatrix_posInvariant_homogeneous`:
  strict quantitative barrier preservation (`ε_X < smSphereAlign hN (x t)` and
  `smMatDiam hN (U t) ^ 2 < B_U`) and Lemma 6.1 for `\eqref{F-5}` when `0 ≤ κ`.
- `Papers.arxiv_2112_14272.sphereMatrix_complete_aggregation_homogeneous`:
  Theorem 6.1, giving exponential decay of `smSphereDiam hN (x t) ^ 2` and
  `smMatDiam hN (U t) ^ 2` as well as `ExhibitsCompleteAggregation hN x U` when `0 < n` and `0 < κ`.
- `Papers.arxiv_2112_14272.sphereMatrix_complete_aggregation_witness`:
  concrete non-degenerate intended-domain witness (`N = 2`, `d = 2`, `n = 2`, `κ = 1`,
  `x₀ 0 ≠ x₀ 1`, `U₀ 0 ≠ U₀ 1`).

## Source correspondence & notes

- `main.tex` lines 2026–2153:
  - Lemma 6.1 (`\label{L6.1}`, lines 2047–2100):
    `Papers.arxiv_2112_14272.sphereMatrix_posInvariant_homogeneous` (and
    `Papers.arxiv_2112_14272.sphereMatrix_invariant_homogeneous`).
  - Theorem 6.1 (`\label{T6.1}`, lines 2105–2142):
    `Papers.arxiv_2112_14272.sphereMatrix_complete_aggregation_homogeneous`.
- In `main.tex`, the alignment lower bound is written with `(n - 1)` in place of
  `n - B_U / 2 > n - 1` (which degenerates at `n = 1`); using `γ₀ = n - B_U / 2 > 0` makes Theorem
  6.1 hold for all `0 < n` (including `n = 1`), whereas `0 < n` is necessary because `n = 0` yields
  `g_{ij} = 0` and a stationary sphere trajectory.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2112_14272

section Helpers

private lemma hasDerivAt_inner_homog {N d n : ℕ} {κ : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ 0 0 x₀ U₀ x U) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ ⟪x s i, x s j⟫_ℝ)
      ((κ / (N : ℝ)) * ∑ k : Fin N,
        ((U t i * (U t k)ᵀ).trace * (⟪x t k, x t j⟫_ℝ - ⟪x t i, x t k⟫_ℝ * ⟪x t i, x t j⟫_ℝ) +
         (U t j * (U t k)ᵀ).trace *
           (⟪x t i, x t k⟫_ℝ - ⟪x t k, x t j⟫_ℝ * ⟪x t i, x t j⟫_ℝ))) t := by
  have hd := hasDerivAt_inner_sphereMatrix hsol t i j
  simpa only [Pi.zero_apply, sub_self, map_zero, LinearMap.zero_apply, inner_zero_right,
    zero_add] using hd

private lemma hasDerivAt_norm_sub_sq_mat_homog {N d n : ℕ} {κ : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ 0 0 x₀ U₀ x U) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ ‖U s i - U s j‖ ^ 2)
      (-(κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪x t i, x t k⟫_ℝ * (U t k * (U t j)ᵀ - (U t i * (U t k)ᵀ) * (U t i * (U t j)ᵀ)).trace +
         ⟪x t j, x t k⟫_ℝ * (U t i * (U t k)ᵀ - (U t i * (U t j)ᵀ) * (U t k * (U t j)ᵀ)).trace))
      t := by
  have hd := hasDerivAt_norm_sub_sq_mat_sphereMatrix hsol t i j
  simpa only [Pi.zero_apply, sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero,
    zero_sub, neg_mul] using hd

private lemma continuous_x {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    Continuous (fun s ↦ x s j) :=
  continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_x s j).continuousAt

private lemma continuous_U {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    Continuous (fun s ↦ U s j) :=
  continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_U s j).continuousAt

private lemma tendsto_sqrt_two_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ Real.sqrt (2 * Real.exp (-c * t))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t ↦ 2 * Real.exp (-c * t)) atTop (𝓝 (2 * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)))
  rw [mul_zero] at hexp
  have hcomp : Tendsto (fun t ↦ Real.sqrt (2 * Real.exp (-c * t))) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hexp
  rwa [Real.sqrt_zero] at hcomp

end Helpers

/-! ### 1. Positive Invariance of the Alignment–Diameter Region (Lemma 6.1) -/

section PositiveInvariance

/-- Tight quantitative positively invariant region for the homogeneous sphere–matrix system
`\eqref{F-5}` (`Ω = 0`, `A = 0`) when `0 ≤ κ`: if `0 < smSphereAlign hN x₀` and
`smMatDiam hN U₀ < √2`, then for all `t ≥ 0`, `smSphereAlign hN x₀ / 2 < smSphereAlign hN (x t)`
and `smMatDiam hN (U t) ^ 2 < (smMatDiam hN U₀ ^ 2 + 2) / 2`. -/
theorem sphereMatrix_invariant_homogeneous {N d n : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 ≤ κ)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀) (hU₀ : smMatDiam hN U₀ < Real.sqrt 2)
    (hsol : IsSphereMatrixSol κ 0 0 x₀ U₀ x U) :
    ∀ t ≥ 0,
      smSphereAlign hN x₀ / 2 < smSphereAlign hN (x t) ∧
      smMatDiam hN (U t) ^ 2 < (smMatDiam hN U₀ ^ 2 + 2) / 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hU_zero : ∀ s j, U s j = 0 := fun s j ↦ by ext a; exact Fin.elim0 a
    have hU₀_zero : ∀ j, U₀ j = 0 := fun j ↦ by ext a; exact Fin.elim0 a
    have hx_const : ∀ t j, x t j = x₀ j := fun t j ↦ by
      have hd : ∀ s, HasDerivAt (fun r ↦ x r j) 0 s := fun s ↦ by
        refine (hsol.hasDerivAt_x s j).congr_deriv ?_
        rw [sphereMatrixFieldX_def]
        simp [hU_zero]
      have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        (fun s ↦ (hd s).deriv) t 0
      simpa [hsol.init_x j] using hc
    have hdiam_zero : ∀ V : Fin N → Matrix (Fin 0) (Fin 0) ℝ,
        (∀ j, V j = 0) → smMatDiam hN V = 0 := fun V hV ↦ by
      rw [smMatDiam_def]
      exact le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by simp [hV p.1, hV p.2])
        ((norm_nonneg _).trans (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖V p.1 - V p.2‖)
          (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩))))
    intro t _
    have hxt : x t = x₀ := funext (hx_const t)
    rw [hxt, hdiam_zero (U t) (hU_zero t), hdiam_zero U₀ hU₀_zero]
    exact ⟨half_lt_self hx₀, by norm_num⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · have hx_const : ∀ t j, x t j = x₀ j := fun t j ↦ by
        have hd : ∀ s, HasDerivAt (fun r ↦ x r j) 0 s := fun s ↦ by
          refine (hsol.hasDerivAt_x s j).congr_deriv ?_
          rw [sphereMatrixFieldX_def]; simp
        have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
          (fun s ↦ (hd s).deriv) t 0
        simpa [hsol.init_x j] using hc
      have hU_const : ∀ t j, U t j = U₀ j := fun t j ↦ by
        have hd : ∀ s, HasDerivAt (fun r ↦ U r j) 0 s := fun s ↦ by
          refine (hsol.hasDerivAt_U s j).congr_deriv ?_
          rw [sphereMatrixFieldU_def]; simp
        have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
          (fun s ↦ (hd s).deriv) t 0
        simpa [hsol.init_U j] using hc
      have hD0_sq : smMatDiam hN U₀ ^ 2 < 2 := by
        calc smMatDiam hN U₀ ^ 2
            < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [smMatDiam_nonneg hN U₀]) hU₀
          _ = 2 := Real.sq_sqrt zero_le_two
      intro t _
      have hxt : x t = x₀ := funext (hx_const t)
      have hUt : U t = U₀ := funext (hU_const t)
      rw [hxt, hUt]
      exact ⟨half_lt_self hx₀, by linarith⟩
    · let εX : ℝ := smSphereAlign hN x₀ / 2
      let BU : ℝ := (smMatDiam hN U₀ ^ 2 + 2) / 2
      let γ₀ : ℝ := (n : ℝ) - BU / 2
      have halign_le1 : smSphereAlign hN x₀ ≤ 1 := smSphereAlign_le_one hN hsol.norm_init
      have hεX_pos : 0 < εX := half_pos hx₀
      have hεX_lt : εX < smSphereAlign hN x₀ := half_lt_self hx₀
      have hεX_lt1 : εX < 1 := by dsimp [εX]; linarith
      have hD0_sq_lt : smMatDiam hN U₀ ^ 2 < 2 := by
        calc smMatDiam hN U₀ ^ 2
            < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [smMatDiam_nonneg hN U₀]) hU₀
          _ = 2 := Real.sq_sqrt zero_le_two
      have hBU_ge1 : 1 ≤ BU := by dsimp [BU]; linarith [sq_nonneg (smMatDiam hN U₀)]
      have hBU_pos : 0 < BU := zero_lt_one.trans_le hBU_ge1
      have hBU_gt : smMatDiam hN U₀ ^ 2 < BU := by dsimp [BU]; linarith
      have hBU_lt2 : BU < 2 := by dsimp [BU]; linarith
      have hγ₀_pos : 0 < γ₀ := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [γ₀]; linarith
      let f : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
        | .inl p, t => εX - ⟪x t p.1, x t p.2⟫_ℝ
        | .inr p, t => ‖U t p.1 - U t p.2‖ ^ 2 - BU
      let f' : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
        | .inl p, t => -((κ / (N : ℝ)) * ∑ k : Fin N,
            ((U t p.1 * (U t k)ᵀ).trace *
                (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
             (U t p.2 * (U t k)ᵀ).trace *
                (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ)))
        | .inr p, t => -(κ / (N : ℝ)) * ∑ k : Fin N,
            (⟪x t p.1, x t k⟫_ℝ *
                (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)).trace +
             ⟪x t p.2, x t k⟫_ℝ *
                (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)).trace)
      have hcont : ∀ c, ContinuousOn (f c) (Ici 0) := fun c ↦ by
        rcases c with ⟨p, q⟩ | ⟨p, q⟩
        · exact (continuous_const.sub
            ((continuous_x hsol p).inner (continuous_x hsol q))).continuousOn
        · exact ((((continuous_U hsol p).sub (continuous_U hsol q)).norm.pow 2).sub
            continuous_const).continuousOn
      have hderiv : ∀ c, ∀ t > 0, HasDerivAt (f c) (f' c t) t := fun c t _ ↦ by
        rcases c with ⟨p, q⟩ | ⟨p, q⟩
        · exact ((hasDerivAt_const t εX).fun_sub (hasDerivAt_inner_homog hsol t p q)).congr_deriv
            (zero_sub _)
        · exact ((hasDerivAt_norm_sub_sq_mat_homog hsol t p q).fun_sub
            (hasDerivAt_const t BU)).congr_deriv (sub_zero _)
      have hf0 : ∀ c, f c 0 < 0 := fun c ↦ by
        rcases c with ⟨p, q⟩ | ⟨p, q⟩
        · simp only [f, hsol.init_x p, hsol.init_x q]
          linarith [smSphereAlign_le hN x₀ p q]
        · simp only [f, hsol.init_U p, hsol.init_U q]
          have hsq : ‖U₀ p - U₀ q‖ ^ 2 ≤ smMatDiam hN U₀ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (le_smMatDiam hN U₀ p q) 2
          linarith
      have hmax : ∀ t > 0, ∀ c, (∀ c', f c' t ≤ 0) → f c t = 0 → f' c t < 0 := by
        intro t _ c hle heq
        have hx_ge : ∀ p q, εX ≤ ⟪x t p, x t q⟫_ℝ := fun p q ↦ by
          have h := hle (.inl (p, q))
          dsimp [f] at h
          linarith
        have hU_le : ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ BU := fun p q ↦ by
          have h := hle (.inr (p, q))
          dsimp [f] at h
          linarith
        have hU_ge : ∀ p q, γ₀ ≤ (U t p * (U t q)ᵀ).trace := fun p q ↦ by
          have hsq := norm_sub_sq_mat_SO (hsol.mem_orthogonalGroup t p)
            (hsol.mem_orthogonalGroup t q)
          have hle' := hU_le p q
          dsimp [γ₀]
          linarith
        rcases c with ⟨i, j⟩ | ⟨i, j⟩
        · have hij : ⟪x t i, x t j⟫_ℝ = εX := by dsimp [f] at heq; linarith
          have hij_pos : 0 < ⟪x t i, x t j⟫_ℝ := hij.symm ▸ hεX_pos
          have hij_min : ∀ p q, ⟪x t i, x t j⟫_ℝ ≤ ⟪x t p, x t q⟫_ℝ := fun p q ↦
            hij.symm ▸ hx_ge p q
          have hcoup := inner_homog_at_min_ge hκ_pos.le hN (hsol.norm_eq_one t) hγ₀_pos.le
            hU_ge hij_pos hij_min
          rw [hij] at hcoup
          have hpos : 0 < (κ * γ₀ / 2) * εX * (1 - εX) :=
            mul_pos (mul_pos (div_pos (mul_pos hκ_pos hγ₀_pos) two_pos) hεX_pos)
              (sub_pos.2 hεX_lt1)
          dsimp [f']
          rw [hij]
          linarith
        · have hij : ‖U t i - U t j‖ ^ 2 = BU := by dsimp [f] at heq; linarith
          have hij_le2 : ‖U t i - U t j‖ ^ 2 ≤ 2 := hij.symm ▸ hBU_lt2.le
          have hij_max : ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ ‖U t i - U t j‖ ^ 2 := fun p q ↦
            hij.symm ▸ hU_le p q
          have hcoup := mat_haRyoo_coupling_le hκ_pos.le hN hεX_pos.le hx_ge
            (fun k ↦ hsol.mem_orthogonalGroup t k) hij_le2 hij_max
          rw [hij] at hcoup
          have hpos : 0 < (κ * εX / 2) * (2 - BU) * BU :=
            mul_pos (mul_pos (div_pos (mul_pos hκ_pos hεX_pos) two_pos) (sub_pos.2 hBU_lt2))
              hBU_pos
          dsimp [f']
          linarith
      have hinv := forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv hf0 hmax
      intro t ht
      refine ⟨?_, ?_⟩
      · have h1 : ∀ p : Fin N × Fin N, εX < ⟪x t p.1, x t p.2⟫_ℝ :=
          fun p ↦ sub_lt_zero.1 (hinv t ht (.inl p))
        change εX < smSphereAlign hN (x t)
        rw [smSphereAlign_def hN (x t)]
        exact (Finset.lt_inf'_iff _).2 fun p _ ↦ h1 p
      · obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
          (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ :
            (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
          (fun q ↦ ‖U t q.1 - U t q.2‖)
        change smMatDiam hN (U t) ^ 2 < BU
        rw [smMatDiam_def hN (U t), hp]
        exact sub_lt_zero.1 (hinv t ht (.inr p))

/-- **Lemma 6.1**: Positive invariance of the region
`0 < smSphereAlign hN (x t)` and `smMatDiam hN (U t) < √2` for `\eqref{F-5}` when `0 ≤ κ`. -/
theorem sphereMatrix_posInvariant_homogeneous {N d n : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 ≤ κ)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀) (hU₀ : smMatDiam hN U₀ < Real.sqrt 2)
    (hsol : IsSphereMatrixSol κ 0 0 x₀ U₀ x U) :
    ∀ t ≥ 0, 0 < smSphereAlign hN (x t) ∧ smMatDiam hN (U t) < Real.sqrt 2 := by
  have hinv := sphereMatrix_invariant_homogeneous hN hκ hx₀ hU₀ hsol
  have hD0_sq : smMatDiam hN U₀ ^ 2 < 2 := by
    calc smMatDiam hN U₀ ^ 2
        < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [smMatDiam_nonneg hN U₀]) hU₀
      _ = 2 := Real.sq_sqrt zero_le_two
  intro t ht
  obtain ⟨hx_gt, hU_lt⟩ := hinv t ht
  refine ⟨lt_trans (half_pos hx₀) hx_gt, ?_⟩
  refine (sq_lt_sq₀ (smMatDiam_nonneg hN (U t)) (Real.sqrt_nonneg 2)).1 ?_
  rw [Real.sq_sqrt zero_le_two]
  linarith

end PositiveInvariance

/-! ### 2. Exponential Complete Aggregation (Theorem 6.1) -/

section CompleteAggregation

/-- **Theorem 6.1**: Exponential complete aggregation for the homogeneous
sphere–matrix system `\eqref{F-5}` (`Ω = 0`, `A = 0`) when `0 < N`, `0 < n`, `0 < κ`,
`0 < smSphereAlign hN x₀`, and `smMatDiam hN U₀ < √2`. -/
theorem sphereMatrix_complete_aggregation_homogeneous {N d n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {κ : ℝ} (hκ : 0 < κ)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : 0 < smSphereAlign hN x₀) (hU₀ : smMatDiam hN U₀ < Real.sqrt 2)
    (hsol : IsSphereMatrixSol κ 0 0 x₀ U₀ x U) :
    (∃ C_X > 0, ∃ c_X > 0, ∃ C_U > 0, ∃ c_U > 0, ∀ t ≥ 0,
      smSphereDiam hN (x t) ^ 2 ≤ C_X * Real.exp (-c_X * t) ∧
      smMatDiam hN (U t) ^ 2 ≤ C_U * Real.exp (-c_U * t)) ∧
    ExhibitsCompleteAggregation hN x U := by
  have hinv := sphereMatrix_invariant_homogeneous hN hκ.le hx₀ hU₀ hsol
  let εX : ℝ := smSphereAlign hN x₀ / 2
  let BU : ℝ := (smMatDiam hN U₀ ^ 2 + 2) / 2
  let γ₀ : ℝ := (n : ℝ) - BU / 2
  have hεX_pos : 0 < εX := half_pos hx₀
  have hD0_sq : smMatDiam hN U₀ ^ 2 < 2 := by
    calc smMatDiam hN U₀ ^ 2
        < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [smMatDiam_nonneg hN U₀]) hU₀
      _ = 2 := Real.sq_sqrt zero_le_two
  have hBU_lt2 : BU < 2 := by dsimp [BU]; linarith
  have hγ₀_pos : 0 < γ₀ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [γ₀]; linarith
  have hx_ge : ∀ t ≥ 0, ∀ p q, εX ≤ ⟪x t p, x t q⟫_ℝ := fun t ht p q ↦
    (hinv t ht).1.le.trans (smSphereAlign_le hN (x t) p q)
  have hU_le : ∀ t ≥ 0, ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ BU := fun t ht p q ↦
    (pow_le_pow_left₀ (norm_nonneg _) (le_smMatDiam hN (U t) p q) 2).trans (hinv t ht).2.le
  have hU_ge : ∀ t ≥ 0, ∀ p q, γ₀ ≤ (U t p * (U t q)ᵀ).trace := fun t ht p q ↦ by
    have hsq := norm_sub_sq_mat_SO (hsol.mem_orthogonalGroup t p)
      (hsol.mem_orthogonalGroup t q)
    have hle' := hU_le t ht p q
    dsimp [γ₀]
    linarith
  let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have : Nonempty (Fin N × Fin N) := ⟨p₀⟩
  let cX : ℝ := κ * γ₀ * εX / 2
  have hcX : 0 < cX := div_pos (mul_pos (mul_pos hκ hγ₀_pos) hεX_pos) two_pos
  let f₁ : Fin N × Fin N → ℝ → ℝ := fun p t ↦ 1 - ⟪x t p.1, x t p.2⟫_ℝ
  let f₁' : Fin N × Fin N → ℝ → ℝ := fun p t ↦ -((κ / (N : ℝ)) * ∑ k : Fin N,
    ((U t p.1 * (U t k)ᵀ).trace *
        (⟪x t k, x t p.2⟫_ℝ - ⟪x t p.1, x t k⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ) +
     (U t p.2 * (U t k)ᵀ).trace *
        (⟪x t p.1, x t k⟫_ℝ - ⟪x t k, x t p.2⟫_ℝ * ⟪x t p.1, x t p.2⟫_ℝ)))
  have hexp₁ := forall_le_exp_of_hasDerivAt_at_max (f := f₁) (f' := f₁') (a := cX) (b := 0) hcX
    (fun p ↦ (continuous_const.sub
      ((continuous_x hsol p.1).inner (continuous_x hsol p.2))).continuousOn)
    (fun p t _ ↦
      ((hasDerivAt_const t 1).fun_sub (hasDerivAt_inner_homog hsol t p.1 p.2)).congr_deriv
        (zero_sub _))
    (fun t ht p hp_max ↦ by
      rw [add_zero]
      have hij_min : ∀ r s, ⟪x t p.1, x t p.2⟫_ℝ ≤ ⟪x t r, x t s⟫_ℝ := fun r s ↦ by
        have hle := Finset.le_sup' (fun q : Fin N × Fin N ↦ f₁ q t) (Finset.mem_univ (r, s))
        rw [← hp_max] at hle
        dsimp [f₁] at hle
        linarith
      have hij_pos : 0 < ⟪x t p.1, x t p.2⟫_ℝ :=
        lt_of_lt_of_le hεX_pos (hx_ge t ht.le p.1 p.2)
      have hcoup := inner_homog_at_min_ge hκ.le hN (hsol.norm_eq_one t) hγ₀_pos.le
        (hU_ge t ht.le) hij_pos hij_min
      have hij_le1 : ⟪x t p.1, x t p.2⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans (by rw [hsol.norm_eq_one t p.1, hsol.norm_eq_one t p.2,
          mul_one])
      have hcX_le : cX * f₁ p t ≤
          (κ * γ₀ / 2) * ⟪x t p.1, x t p.2⟫_ℝ * (1 - ⟪x t p.1, x t p.2⟫_ℝ) := by
        have h1 : (κ * γ₀ / 2) * εX ≤ (κ * γ₀ / 2) * ⟪x t p.1, x t p.2⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hx_ge t ht.le p.1 p.2)
            (div_nonneg (mul_nonneg hκ.le hγ₀_pos.le) zero_le_two)
        have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hij_le1)
        dsimp [cX, f₁]
        linarith
      dsimp [f₁']
      linarith)
  have hMX_le : Finset.univ.sup' Finset.univ_nonempty (fun q : Fin N × Fin N ↦ f₁ q 0) ≤ 1 := by
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    dsimp [f₁]
    rw [hsol.init_x q.1, hsol.init_x q.2]
    linarith [hx₀.trans_le (smSphereAlign_le hN x₀ q.1 q.2)]
  have hX_rate : ∀ t ≥ 0, smSphereDiam hN (x t) ^ 2 ≤ 2 * Real.exp (-cX * t) := fun t ht ↦ by
    rw [smSphereDiam_sq hN (hsol.norm_eq_one t)]
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup'
      (⟨p₀, Finset.mem_univ p₀⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
      (fun r ↦ ‖x t r.1 - x t r.2‖)
    obtain ⟨q', -, hq'⟩ := Finset.exists_mem_eq_inf'
      (⟨p₀, Finset.mem_univ p₀⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
      (fun r ↦ ⟪x t r.1, x t r.2⟫_ℝ)
    have hq'' : smSphereAlign hN (x t) = ⟪x t q'.1, x t q'.2⟫_ℝ := by
      rw [smSphereAlign_def, hq']
    have hdec := hexp₁ t ht q'
    simp only [zero_div, zero_mul, add_zero] at hdec
    have hdec1 : f₁ q' t ≤ Real.exp (-cX * t) := hdec.trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hMX_le (Real.exp_pos _).le)
    rw [hq'']
    dsimp [f₁] at hdec1
    linarith
  let cU : ℝ := κ * εX * (2 - BU) / 2
  have hcU : 0 < cU := div_pos (mul_pos (mul_pos hκ hεX_pos) (sub_pos.2 hBU_lt2)) two_pos
  let f₂ : Fin N × Fin N → ℝ → ℝ := fun p t ↦ ‖U t p.1 - U t p.2‖ ^ 2
  let f₂' : Fin N × Fin N → ℝ → ℝ := fun p t ↦ -(κ / (N : ℝ)) * ∑ k : Fin N,
    (⟪x t p.1, x t k⟫_ℝ *
        (U t k * (U t p.2)ᵀ - (U t p.1 * (U t k)ᵀ) * (U t p.1 * (U t p.2)ᵀ)).trace +
     ⟪x t p.2, x t k⟫_ℝ *
        (U t p.1 * (U t k)ᵀ - (U t p.1 * (U t p.2)ᵀ) * (U t k * (U t p.2)ᵀ)).trace)
  have hexp₂ := forall_le_exp_of_hasDerivAt_at_max (f := f₂) (f' := f₂') (a := cU) (b := 0) hcU
    (fun p ↦ (((continuous_U hsol p.1).sub (continuous_U hsol p.2)).norm.pow 2).continuousOn)
    (fun p t _ ↦ hasDerivAt_norm_sub_sq_mat_homog hsol t p.1 p.2)
    (fun t ht p hp_max ↦ by
      rw [add_zero]
      have hij_max : ∀ r s, ‖U t r - U t s‖ ^ 2 ≤ ‖U t p.1 - U t p.2‖ ^ 2 := fun r s ↦ by
        have hle := Finset.le_sup' (fun q : Fin N × Fin N ↦ f₂ q t) (Finset.mem_univ (r, s))
        rw [← hp_max] at hle
        exact hle
      have hij_leBU : ‖U t p.1 - U t p.2‖ ^ 2 ≤ BU := hU_le t ht.le p.1 p.2
      have hcoup := mat_haRyoo_coupling_le hκ.le hN hεX_pos.le (hx_ge t ht.le)
        (fun k ↦ hsol.mem_orthogonalGroup t k) (hij_leBU.trans hBU_lt2.le) hij_max
      have hcU_le : -(κ * εX / 2) * (2 - ‖U t p.1 - U t p.2‖ ^ 2) * ‖U t p.1 - U t p.2‖ ^ 2 ≤
          -cU * f₂ p t := by
        have h1 : 2 - BU ≤ 2 - ‖U t p.1 - U t p.2‖ ^ 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hκ.le hεX_pos.le)
          zero_le_two)
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖U t p.1 - U t p.2‖)
        dsimp [cU, f₂]
        linarith
      exact hcoup.trans hcU_le)
  have hMU_le : Finset.univ.sup' Finset.univ_nonempty (fun q : Fin N × Fin N ↦ f₂ q 0) ≤ 2 := by
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    dsimp [f₂]
    rw [hsol.init_U q.1, hsol.init_U q.2]
    have hsq : ‖U₀ q.1 - U₀ q.2‖ ^ 2 ≤ smMatDiam hN U₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_smMatDiam hN U₀ q.1 q.2) 2
    exact hsq.trans hD0_sq.le
  have hU_rate : ∀ t ≥ 0, smMatDiam hN (U t) ^ 2 ≤ 2 * Real.exp (-cU * t) := fun t ht ↦ by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup'
      (⟨p₀, Finset.mem_univ p₀⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
      (fun r ↦ ‖U t r.1 - U t r.2‖)
    rw [smMatDiam_def, hq]
    have hdec := hexp₂ t ht q
    simp only [zero_div, zero_mul, add_zero] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right hMU_le (Real.exp_pos _).le)
  refine ⟨⟨2, zero_lt_two, cX, hcX, 2, zero_lt_two, cU, hcU,
    fun t ht ↦ ⟨hX_rate t ht, hU_rate t ht⟩⟩, ?_⟩
  rw [exhibitsCompleteAggregation_iff]
  have hbound_lo : ∀ t ≥ 0, 0 ≤ (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨p₀, Finset.mem_univ p₀⟩ fun p ↦ ‖x t p.1 - x t p.2‖ + ‖U t p.1 - U t p.2‖ :=
    fun t _ ↦ (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x t p.1 - x t p.2‖ + ‖U t p.1 - U t p.2‖)
        (Finset.mem_univ p₀))
  have hbound_hi : ∀ t ≥ 0, (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨p₀, Finset.mem_univ p₀⟩ (fun p ↦ ‖x t p.1 - x t p.2‖ + ‖U t p.1 - U t p.2‖) ≤
      Real.sqrt (2 * Real.exp (-cX * t)) + Real.sqrt (2 * Real.exp (-cU * t)) := fun t ht ↦ by
    refine Finset.sup'_le _ _ fun p _ ↦ add_le_add ?_ ?_
    · exact (le_smSphereDiam hN (x t) p.1 p.2).trans (Real.le_sqrt_of_sq_le (hX_rate t ht))
    · exact (le_smMatDiam hN (U t) p.1 p.2).trans (Real.le_sqrt_of_sq_le (hU_rate t ht))
  have hlim_rhs : Tendsto
      (fun t ↦ Real.sqrt (2 * Real.exp (-cX * t)) + Real.sqrt (2 * Real.exp (-cU * t)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_sqrt_two_mul_exp hcX).add (tendsto_sqrt_two_mul_exp hcU)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (eventually_atTop.2 ⟨0, hbound_lo⟩) (eventually_atTop.2 ⟨0, hbound_hi⟩)

end CompleteAggregation

/-! ### 3. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate intended-domain witness (`N = 2`, `d = 2`, `n = 2`, `κ = 1`,
`x₀ 0 ≠ x₀ 1`, `U₀ 0 ≠ U₀ 1`) satisfying every hypothesis and conclusion of
`Papers.arxiv_2112_14272.sphereMatrix_complete_aggregation_homogeneous`. -/
theorem sphereMatrix_complete_aggregation_witness :
    ∃ (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      x₀ 0 ≠ x₀ 1 ∧ U₀ 0 ≠ U₀ 1 ∧
      0 < smSphereAlign (by decide : 0 < 2) x₀ ∧
      smMatDiam (by decide : 0 < 2) U₀ < Real.sqrt 2 ∧
      IsSphereMatrixSol (1 : ℝ) 0 0 x₀ U₀ x U ∧
      (∃ C_X > 0, ∃ c_X > 0, ∃ C_U > 0, ∃ c_U > 0, ∀ t ≥ 0,
        smSphereDiam (by decide : 0 < 2) (x t) ^ 2 ≤ C_X * Real.exp (-c_X * t) ∧
        smMatDiam (by decide : 0 < 2) (U t) ^ 2 ≤ C_U * Real.exp (-c_U * t)) ∧
      ExhibitsCompleteAggregation (by decide : 0 < 2) x U := by
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then 1 else 0)
    else WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (3 / 5 : ℝ) else 4 / 5)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 4 / 5 | 0, 1 => -(3 / 5) | 1, 0 => 3 / 5 | 1, 1 => 4 / 5
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, R]
  have hx₀_ne : x₀ 0 ≠ x₀ 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [x₀] at h0
  have hU₀_ne : U₀ 0 ≠ U₀ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [U₀, R] at h01
  have hx₀_norm : ∀ j, ‖x₀ j‖ = 1 := fun j ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases j <;> norm_num [x₀]
  have hR_so2 : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    norm_num [R]
  have hU₀_so2 : ∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j
    · simp [U₀]
    · simp [U₀, hR_so2]
  have hx₀_align : 0 < smSphereAlign (by decide : 0 < 2) x₀ := by
    rw [smSphereAlign_def]
    refine (Finset.lt_inf'_iff _).2 fun p _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [x₀]
  have hR_dist_sq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 < 2 := by
    rw [norm_sub_sq_mat_SO (one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)) hR_so2.1, Matrix.one_mul,
      Matrix.trace_transpose]
    have htr : R.trace = 8 / 5 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, R, Matrix.of_apply]
      norm_num
    rw [htr]
    norm_num
  have hR_dist : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ < Real.sqrt 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1
      (hR_dist_sq.trans_eq (Real.sq_sqrt zero_le_two).symm)
  have hU₀_diam : smMatDiam (by decide : 0 < 2) U₀ < Real.sqrt 2 := by
    rw [smMatDiam_def]
    refine (Finset.sup'_lt_iff _).2 fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [U₀, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, norm_zero, norm_sub_rev R 1, hR_dist, Real.sqrt_pos.2 zero_lt_two]
  obtain ⟨⟨x, U⟩, hsol, -⟩ := existsUnique_sphereMatrixSol (by decide : 0 < 2) (1 : ℝ) 0 0
    (fun _ ↦ by simp) (fun _ ↦ by simp) hx₀_norm hU₀_so2
  obtain ⟨hrate, hagg⟩ := sphereMatrix_complete_aggregation_homogeneous (by decide : 0 < 2)
    (by decide : 0 < 2) zero_lt_one hx₀_align hU₀_diam hsol
  exact ⟨x₀, U₀, x, U, hx₀_ne, hU₀_ne, hx₀_align, hU₀_diam, hsol, hrate, hagg⟩

end Witness

end Papers.arxiv_2112_14272

end

end
