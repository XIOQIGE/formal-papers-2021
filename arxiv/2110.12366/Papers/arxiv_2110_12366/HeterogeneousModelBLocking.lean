module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2110_12366.ContinuousLohe
public import Papers.arxiv_2110_12366.DiscreteTruncation
public import Papers.arxiv_2110_12366.HeterogeneousModelB

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Heterogeneous Discrete Lohe Matrix Model B: State-Locking and Uniform-in-Time Convergence

Formalizes Section 6.1.3 of the paper for Discrete Lohe Matrix Model B (`dlmBFlow`): Theorem 6.6
on exponential asymptotic state-locking and uniform-in-time `O(h)` convergence
`(D-15)` to the continuous Lohe matrix flow, together with a concrete `d = 2, N = 2` non-vacuity
witness, all proved under standard Lean axioms.

## Main declarations

- `dlmBFlow_asymptotic_state_locking`: Theorem 6.6(i), exponential convergence of
  `U_i(n) U_j(n)ᴴ` and `ExhibitsDiscreteStateLocking (dlmBFlow H κ h U₀)`.
- `dlmBFlow_uniform_in_time_convergence_of_limit`: sharp `\beta \to 0^+` limit version of
  Theorem 6.6(ii) (`\label{T6.2}`, `(D-15)`).
- `dlmBFlow_uniform_in_time_convergence`: Theorem 6.6(ii) (`\label{T6.2}`, `(D-15)`),
  uniform-in-time `O(h)` convergence
  `\limsup_{h \to 0^+} \sup_{n \ge 0} d(\mathcal{U}^h(n), \mathcal{U}(n h)) = 0`.
- `exists_dlmBFlow_thm62_witness`: concrete `d = 2, N = 2` non-vacuity witness.

## Source correspondence

Corresponds to Section 6.1.3 of `main.tex` (`arXiv:2110.12366v3`):
- Theorem 6.6 (`\label{T6.2}`, `(D-15)`, lines 1384–1418).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

private theorem cubic_eval_eq_prod {Λ c x : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    Λ * x - x ^ 3 - c =
      (x - cubicAlpha1 Λ c) * (cubicAlpha2 Λ c - x) * (x - cubicAlpha3 Λ c) := by
  have hv := cubic_vieta_factorization hΛ hc₀ hc x
  linarith

/-! ### Section 6.1.3: State-Locking & Uniform-in-Time Convergence (Theorem 6.6) -/

section Theorem62

variable {N d : ℕ}

/-- **Theorem 6.6(i)** (`\label{T6.2}`, `main.tex:1389–1392`): under `0 < \beta = \kappa h <
\beta_1`, `\mathcal{D}(\mathcal{H}) / \kappa < \frac{1}{2}(\Lambda(\beta) M(\beta) -
M(\beta)^3)`, and `\mathcal{U}^0 \in \mathcal{B}(\alpha_2)`, Discrete Lohe Matrix Model B
achieves exponential asymptotic state-locking. -/
theorem dlmBFlow_asymptotic_state_locking {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hβ : κ * h < betaOne)
    (hDH : ensembleDiam H / κ <
      (1 / 2) * (lambdaFn (κ * h) * mFn (κ * h) - mFn (κ * h) ^ 3))
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : U₀ ∈ ensembleBall (cubicAlpha2 (lambdaFn (κ * h)) (2 * ensembleDiam H / κ))) :
    ExhibitsDiscreteStateLocking (dlmBFlow H κ h U₀) ∧
      ∃ (L : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ) (C₀ C : ℝ),
        0 ≤ C₀ ∧ C ∈ Ioo (0 : ℝ) 1 ∧
        (open scoped Matrix.Norms.Frobenius in
          ∀ i j : Fin N, Tendsto (fun n ↦
            dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h U₀ n j)ᴴ) atTop (𝓝 (L i j))) ∧
        (∀ i j : Fin N, ∀ n : ℕ,
          frobNorm (dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h U₀ n j)ᴴ - L i j) ≤
            C₀ * C ^ n) := by
  have hβ₀ : 0 < κ * h := mul_pos hκ hh
  have hβ_zero : κ * h < betaZero := hβ.trans betaOne_lt_betaZero
  have hΛ : 0 < lambdaFn (κ * h) := (lambdaFn_pos_iff hβ₀.le).2 hβ_zero
  have hM_pos : 0 < mFn (κ * h) := (mFn_pos_iff hβ₀.le).2 hβ
  have hM_lt : mFn (κ * h) < Real.sqrt (lambdaFn (κ * h) / 3) :=
    mFn_lt_sqrt_lambdaFn_div_three hβ₀.le hβ
  set Λ := lambdaFn (κ * h)
  set c := 2 * ensembleDiam H / κ
  have hc₀ : 0 ≤ c := div_nonneg (mul_nonneg zero_le_two (ensembleDiam_nonneg H)) hκ.le
  have hc_lt_M : c < Λ * mFn (κ * h) - mFn (κ * h) ^ 3 := by
    have : c = 2 * (ensembleDiam H / κ) := by dsimp only [c]; ring
    linarith
  have hM_eval_lt : Λ * mFn (κ * h) - mFn (κ * h) ^ 3 < 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := by
    have hmono := strictMonoOn_cubicDepressed hΛ.le (Set.mem_Icc.2 ⟨hM_pos.le, hM_lt.le⟩)
      (Set.mem_Icc.2 ⟨Real.sqrt_nonneg _, le_rfl⟩) hM_lt
    have hmax : Λ * Real.sqrt (Λ / 3) - (Real.sqrt (Λ / 3)) ^ 3 = 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := by
      have hsq : Real.sqrt (Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by positivity)
      have hrpow : (Λ / 3) ^ ((3 : ℝ) / 2) = (Λ / 3) * Real.sqrt (Λ / 3) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hrpow]; nlinarith [pow_succ (Real.sqrt (Λ / 3)) 2]
    linarith
  have hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := hc_lt_M.trans hM_eval_lt
  have hDH_prop : ensembleDiam H / κ < (Λ / 3) ^ ((3 : ℝ) / 2) := by
    have : c = 2 * (ensembleDiam H / κ) := by dsimp only [c]; ring
    linarith
  have hα₁_lt_M : cubicAlpha1 Λ c < mFn (κ * h) :=
    cubicAlpha1_lt_of_lt_eval hΛ hc₀ hM_pos.le hM_lt.le hc_lt_M
  let α : ℝ := (cubicAlpha1 Λ c + mFn (κ * h)) / 2
  have hα₁_lt : cubicAlpha1 Λ c < α := by dsimp only [α]; linarith
  have hα_lt_M : α < mFn (κ * h) := by dsimp only [α]; linarith
  have hα₀ : 0 < α := (cubicAlpha1_nonneg hΛ hc₀ hc).trans_lt hα₁_lt
  have hα₂ : α < cubicAlpha2 Λ c :=
    hα_lt_M.trans (hM_lt.trans (sqrt_div_three_lt_cubicAlpha2 hΛ hc₀ hc))
  obtain ⟨n₀, hn₀⟩ := dlmBFlow_eventually_mem_ensembleBall hH hκ hh hβ_zero hDH_prop hU₀ hinit
    hα₁_lt hα₂
  let V₀ := dlmBFlow H κ h U₀ n₀
  let Vtilde₀ := dlmBFlow H κ h U₀ (n₀ + 1)
  have hV₀_u := dlmBFlow_mem_unitaryGroup (κ := κ) (h := h) hH hU₀ n₀
  have hVt₀_u := dlmBFlow_mem_unitaryGroup (κ := κ) (h := h) hH hU₀ (n₀ + 1)
  have hballV : ∀ n : ℕ, dlmBFlow H κ h V₀ n ∈ closedEnsembleBall α := fun n ↦ by
    rw [← dlmBFlow_add]
    exact mem_closedEnsembleBall_iff.2 (mem_ensembleBall_iff.1 (hn₀ (n₀ + n) (by omega))).le
  have hballVt : ∀ n : ℕ, dlmBFlow H κ h Vtilde₀ n ∈ closedEnsembleBall α := fun n ↦ by
    rw [← dlmBFlow_add]
    exact mem_closedEnsembleBall_iff.2 (mem_ensembleBall_iff.1 (hn₀ (n₀ + 1 + n) (by omega))).le
  obtain ⟨hC_mem, hrate⟩ :=
    dlmBFlow_relPosDist_le hH hκ hh hβ hα₀ hα_lt_M hV₀_u hVt₀_u hballV hballVt
  set C := Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α))
  have hstep_rel : ∀ (i j : Fin N) (m : ℕ),
      frobNorm (dlmBFlow H κ h U₀ (n₀ + (m + 1)) i * (dlmBFlow H κ h U₀ (n₀ + (m + 1)) j)ᴴ -
        dlmBFlow H κ h U₀ (n₀ + m) i * (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ) ≤
      relPosDist V₀ Vtilde₀ * C ^ m := fun i j m ↦ by
    have h1 : dlmBFlow H κ h U₀ (n₀ + (m + 1)) = dlmBFlow H κ h Vtilde₀ m := by
      rw [show n₀ + (m + 1) = (n₀ + 1) + m by omega, dlmBFlow_add]
    have h2 : dlmBFlow H κ h U₀ (n₀ + m) = dlmBFlow H κ h V₀ m := dlmBFlow_add H κ h U₀ n₀ m
    rw [h1, h2, frobNorm_sub_rev]
    exact (frobNorm_relPos_le_relPosDist _ _ i j).trans (by linarith [hrate m])
  have hmem_pair : ∀ (i j : Fin N) (m : ℕ),
      dlmBFlow H κ h U₀ (n₀ + m) i * (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ ∈
        Matrix.unitaryGroup (Fin d) ℂ := fun i j m ↦ by
    have hj_ct : (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Matrix.mem_unitaryGroup_iff.2 (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact (dlmBFlow_mem_unitaryGroup (κ := κ) (h := h) hH hU₀ (n₀ + m) j).1)
    exact Submonoid.mul_mem _ (dlmBFlow_mem_unitaryGroup (κ := κ) (h := h) hH hU₀ (n₀ + m) i) hj_ct
  have hex_pair : ∀ i j : Fin N, ∃ Lij ∈ Matrix.unitaryGroup (Fin d) ℂ,
      (open scoped Matrix.Norms.Frobenius in
        Tendsto (fun m ↦ dlmBFlow H κ h U₀ (n₀ + m) i * (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ)
          atTop (𝓝 Lij)) ∧
      ∀ m : ℕ, frobNorm (dlmBFlow H κ h U₀ (n₀ + m) i * (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ - Lij) ≤
        (relPosDist V₀ Vtilde₀ / (1 - C)) * C ^ m := fun i j ↦
    unitary_tendsto_limit_of_geometric (hmem_pair i j) hC_mem.1.le hC_mem.2
      (relPosDist_nonneg _ _) (hstep_rel i j)
  let L : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ := fun i j ↦ Classical.choose (hex_pair i j)
  have hL_spec : ∀ i j : Fin N, L i j ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (open scoped Matrix.Norms.Frobenius in
        Tendsto (fun m ↦ dlmBFlow H κ h U₀ (n₀ + m) i * (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ)
          atTop (𝓝 (L i j))) ∧
      ∀ m : ℕ, frobNorm (dlmBFlow H κ h U₀ (n₀ + m) i * (dlmBFlow H κ h U₀ (n₀ + m) j)ᴴ -
          L i j) ≤ (relPosDist V₀ Vtilde₀ / (1 - C)) * C ^ m :=
    fun i j ↦ Classical.choose_spec (hex_pair i j)
  have hL_tend : open scoped Matrix.Norms.Frobenius in
      ∀ i j : Fin N, Tendsto (fun n ↦ dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h U₀ n j)ᴴ)
        atTop (𝓝 (L i j)) := fun i j ↦ by
    rw [← tendsto_add_atTop_iff_nat n₀]
    simpa only [add_comm] using (hL_spec i j).2.1
  let C₀ : ℝ := max ((relPosDist V₀ Vtilde₀ / (1 - C)) / C ^ n₀)
    ((2 * Real.sqrt d) / C ^ n₀)
  have hCn₀_pos : 0 < C ^ n₀ := pow_pos hC_mem.1 n₀
  have hC₀_nonneg : 0 ≤ C₀ := le_trans (div_nonneg (by positivity) hCn₀_pos.le) (le_max_right _ _)
  refine ⟨exhibitsDiscreteStateLocking_iff.2 fun i j ↦ ⟨L i j, hL_tend i j⟩,
    L, C₀, C, hC₀_nonneg, hC_mem, hL_tend, fun i j n ↦ ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := (hL_spec i j).2.2 m
    have h2 : (relPosDist V₀ Vtilde₀ / (1 - C)) * C ^ m =
        ((relPosDist V₀ Vtilde₀ / (1 - C)) / C ^ n₀) * C ^ (n₀ + m) := by
      rw [pow_add]; field_simp [hCn₀_pos.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hC_mem.1.le _))
  · have hP_u : dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h U₀ n j)ᴴ ∈
        Matrix.unitaryGroup (Fin d) ℂ := by
      have hj_ct : (dlmBFlow H κ h U₀ n j)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
        Matrix.mem_unitaryGroup_iff.2 (by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact (dlmBFlow_mem_unitaryGroup (κ := κ) (h := h) hH hU₀ n j).1)
      exact Submonoid.mul_mem _ (dlmBFlow_mem_unitaryGroup (κ := κ) (h := h) hH hU₀ n i) hj_ct
    have hnorm_u : ∀ W : Matrix (Fin d) (Fin d) ℂ, W ∈ Matrix.unitaryGroup (Fin d) ℂ →
        frobNorm W = Real.sqrt d := fun W hW ↦ by
      rw [← Matrix.one_mul W, frobNorm_mul_unitary hW, frobNorm_one_eq_sqrt]
    have htri : frobNorm (dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h U₀ n j)ᴴ - L i j) ≤
        2 * Real.sqrt d := by
      have hsub := frobNorm_add_le (dlmBFlow H κ h U₀ n i * (dlmBFlow H κ h U₀ n j)ᴴ) (-L i j)
      rw [← sub_eq_add_neg, frobNorm_neg, hnorm_u _ hP_u, hnorm_u _ (hL_spec i j).1] at hsub
      linarith
    have hpow_le : C ^ n₀ ≤ C ^ n := pow_le_pow_of_le_one hC_mem.1.le hC_mem.2.le hn.le
    have h1 : 2 * Real.sqrt d ≤ ((2 * Real.sqrt d) / C ^ n₀) * C ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hCn₀_pos]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact htri.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hC_mem.1.le _)))

private theorem cubicAlpha2_mono_lambda {Λ₁ Λ₂ c : ℝ} (hΛ₁ : 0 < Λ₁) (hΛ₁₂ : Λ₁ ≤ Λ₂)
    (hc₀ : 0 ≤ c) (hc₁ : c < 2 * (Λ₁ / 3) ^ ((3 : ℝ) / 2)) :
    cubicAlpha2 Λ₁ c ≤ cubicAlpha2 Λ₂ c := by
  have hΛ₂ : 0 < Λ₂ := hΛ₁.trans_le hΛ₁₂
  have hc₂ : c < 2 * (Λ₂ / 3) ^ ((3 : ℝ) / 2) := hc₁.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      zero_le_two)
  set x₁ := cubicAlpha2 Λ₁ c
  set x₂ := cubicAlpha2 Λ₂ c
  have hx₁_pos : 0 < x₁ :=
    (Real.sqrt_pos.2 (by positivity)).trans (sqrt_div_three_lt_cubicAlpha2 hΛ₁ hc₀ hc₁)
  have hx₁_eq : Λ₁ * x₁ - x₁ ^ 3 = c := cubicAlpha2_eq hΛ₁ hc₀ hc₁
  have hx₂_eq : Λ₂ * x₂ - x₂ ^ 3 = c := cubicAlpha2_eq hΛ₂ hc₀ hc₂
  have hx₂_gt : Real.sqrt (Λ₂ / 3) < x₂ := sqrt_div_three_lt_cubicAlpha2 hΛ₂ hc₀ hc₂
  by_contra hlt
  push Not at hlt
  have hanti : ∀ u v : ℝ, Real.sqrt (Λ₂ / 3) ≤ u → u < v → Λ₂ * v - v ^ 3 < Λ₂ * u - u ^ 3 :=
    fun u v hu huv ↦ by
      have hsq : Λ₂ / 3 ≤ u ^ 2 := by
        have := (sq_le_sq₀ (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hu)).2 hu
        rwa [Real.sq_sqrt (by positivity)] at this
      have hpos : 0 < u ^ 2 + u * v + v ^ 2 - Λ₂ := by
        nlinarith [Real.sqrt_nonneg (Λ₂ / 3)]
      nlinarith
  have hlt_eval := hanti x₂ x₁ hx₂_gt.le hlt
  have hle_eval : Λ₁ * x₁ - x₁ ^ 3 ≤ Λ₂ * x₁ - x₁ ^ 3 := by nlinarith
  linarith

private theorem exists_kappa_e_of_lt_alpha2 {D κ D₀ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hDH : D / κ < 17 / 54) (hD₀ : D₀ < cubicAlpha2 2 (2 * D / κ)) :
    ∃ κ_e : ℝ, (54 / 17 : ℝ) * D < κ_e ∧ κ_e < κ ∧
      D₀ < cubicAlpha2 2 (2 * D / κ_e) := by
  set c := 2 * D / κ
  have hc₀ : 0 < c := by positivity
  have hc_lt_17 : c < 17 / 27 := by
    have : c = 2 * (D / κ) := by dsimp only [c]; ring
    linarith
  have h17_adm : (17 / 27 : ℝ) < 2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) := by
    have hsq : (17 / 27 : ℝ) ^ 2 < (2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hr : (((2 : ℝ) / 3) ^ ((3 : ℝ) / 2)) ^ 2 = (2 / 3 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, hr]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).1 hsq
  have hc_adm : c < 2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) := hc_lt_17.trans h17_adm
  have hsqrt_lt : Real.sqrt (2 / 3) < cubicAlpha2 2 c :=
    sqrt_div_three_lt_cubicAlpha2 two_pos hc₀.le hc_adm
  let x₀ : ℝ := (max D₀ (Real.sqrt (2 / 3)) + cubicAlpha2 2 c) / 2
  have hx₀_gt_D₀ : D₀ < x₀ := by
    dsimp only [x₀]; linarith [le_max_left D₀ (Real.sqrt (2 / 3)), max_lt hD₀ hsqrt_lt]
  have hx₀_gt_sqrt : Real.sqrt (2 / 3) < x₀ := by
    dsimp only [x₀]; linarith [le_max_right D₀ (Real.sqrt (2 / 3)), max_lt hD₀ hsqrt_lt]
  have hx₀_lt_α₂ : x₀ < cubicAlpha2 2 c := by dsimp only [x₀]; linarith [max_lt hD₀ hsqrt_lt]
  have hx₀_eval : c < 2 * x₀ - x₀ ^ 3 := by
    have h1 := cubic_eval_eq_prod two_pos hc₀.le hc_adm (x := x₀)
    have hα₁_lt : cubicAlpha1 2 c < Real.sqrt (2 / 3) :=
      cubicAlpha1_lt_sqrt_div_three two_pos hc₀.le hc_adm
    have hα₃_neg : cubicAlpha3 2 c < 0 := cubicAlpha3_neg two_pos hc₀.le hc_adm
    have hprod_pos : 0 < (x₀ - cubicAlpha1 2 c) * (cubicAlpha2 2 c - x₀) * (x₀ - cubicAlpha3 2 c) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith [Real.sqrt_nonneg (2 / 3)])
    linarith
  let c_e : ℝ := (c + min (2 * x₀ - x₀ ^ 3) (17 / 27)) / 2
  have hc_lt_ce : c < c_e := by dsimp only [c_e]; linarith [lt_min hx₀_eval hc_lt_17]
  have hce_lt_x₀ : c_e < 2 * x₀ - x₀ ^ 3 := by
    dsimp only [c_e]
    linarith [min_le_left (2 * x₀ - x₀ ^ 3) (17 / 27 : ℝ), lt_min hx₀_eval hc_lt_17]
  have hce_lt_17 : c_e < 17 / 27 := by
    dsimp only [c_e]
    linarith [min_le_right (2 * x₀ - x₀ ^ 3) (17 / 27 : ℝ), lt_min hx₀_eval hc_lt_17]
  have hce_pos : 0 < c_e := hc₀.trans hc_lt_ce
  have hce_adm : c_e < 2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) := hce_lt_17.trans h17_adm
  let κ_e : ℝ := 2 * D / c_e
  have hκ_e_eq : 2 * D / κ_e = c_e := by dsimp only [κ_e]; field_simp [hD.ne', hce_pos.ne']
  have hκ_e_gt : (54 / 17 : ℝ) * D < κ_e := by
    dsimp only [κ_e]
    rw [lt_div_iff₀ hce_pos]
    have h1 : (54 / 17 : ℝ) * D * c_e < (54 / 17 : ℝ) * D * (17 / 27 : ℝ) :=
      mul_lt_mul_of_pos_left hce_lt_17 (by positivity)
    linarith
  have hκ_e_lt : κ_e < κ := by
    dsimp only [κ_e]; rw [div_lt_iff₀ hce_pos]
    have hmul : c * κ = 2 * D := by dsimp only [c]; field_simp [hκ.ne']
    nlinarith
  have hx₀_lt_α₂e : x₀ < cubicAlpha2 2 c_e := by
    have hα₂e_gt : Real.sqrt (2 / 3) < cubicAlpha2 2 c_e :=
      sqrt_div_three_lt_cubicAlpha2 two_pos hce_pos.le hce_adm
    have hα₂e_pos : 0 ≤ cubicAlpha2 2 c_e := (Real.sqrt_nonneg _).trans hα₂e_gt.le
    have hα₂e_eq : 2 * cubicAlpha2 2 c_e - cubicAlpha2 2 c_e ^ 3 = c_e :=
      cubicAlpha2_eq two_pos hce_pos.le hce_adm
    by_contra hge
    push Not at hge
    have hsq : (2 : ℝ) / 3 ≤ cubicAlpha2 2 c_e ^ 2 := by
      have := (sq_le_sq₀ (Real.sqrt_nonneg _) hα₂e_pos).2 hα₂e_gt.le
      rwa [Real.sq_sqrt (by norm_num)] at this
    have hpos : 0 ≤ (x₀ - cubicAlpha2 2 c_e) *
        (x₀ ^ 2 + x₀ * cubicAlpha2 2 c_e + cubicAlpha2 2 c_e ^ 2 - 2) :=
      mul_nonneg (by linarith) (by nlinarith [Real.sqrt_nonneg (2 / 3)])
    nlinarith
  exact ⟨κ_e, hκ_e_gt, hκ_e_lt, by rw [hκ_e_eq]; exact hx₀_gt_D₀.trans hx₀_lt_α₂e⟩

private theorem dlmBFlow_uniform_entry_bounds
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ : ℝ} (hκ : 0 < κ) (hDH : ensembleDiam H / κ < 17 / 54)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / κ))) :
    ∃ h₁ > (0 : ℝ), ∃ M_T ≥ (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ K₂' ≥ (0 : ℝ), ∃ α' : ℝ,
      ∀ h ∈ Ioo (0 : ℝ) h₁,
        h ≤ 1 ∧ c₀ * h < 1 ∧ 0 < κ * h ∧ κ * h < betaOne ∧ 0 < α' ∧ α' < mFn (κ * h) ∧
        (∀ t ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin N,
          frobNorm (dlmBStep H κ s (fun k ↦ U k t) i - U i (t + s)) ≤ K₂' * s ^ 2) ∧
        Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α')) ≤ 1 - c₀ * h ∧
        ∃ N₀ : ℕ,
          (∀ n ≤ N₀, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n)
            (fun k ↦ U k ((n : ℝ) * h)) ≤ 2 * M_T * h) ∧
          (∀ m : ℕ, dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + m) ∈ closedEnsembleBall α') ∧
          (∀ m : ℕ, (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)) ∈ closedEnsembleBall α') := by
  set c := 2 * ensembleDiam H / κ
  have hc₀ : 0 ≤ c := div_nonneg (mul_nonneg zero_le_two (ensembleDiam_nonneg H)) hκ.le
  have hc_lt_17 : c < 17 / 27 := by
    have : c = 2 * (ensembleDiam H / κ) := by dsimp only [c]; ring
    linarith
  have h17_adm : (17 / 27 : ℝ) < 2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) := by
    have hsq : (17 / 27 : ℝ) ^ 2 < (2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hr : (((2 : ℝ) / 3) ^ ((3 : ℝ) / 2)) ^ 2 = (2 / 3 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [mul_pow, hr]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).1 hsq
  have hc_adm : c < 2 * ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) := hc_lt_17.trans h17_adm
  have hα₁_lt_third : cubicAlpha1 2 c < 1 / 3 := by
    refine cubicAlpha1_lt_of_lt_eval two_pos hc₀ (by norm_num) ?_ (by linarith)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  let η : ℝ := (cubicAlpha1 2 c + 1 / 3) / 2
  have hη_gt : cubicAlpha1 2 c < η := by dsimp only [η]; linarith
  have hη_lt : η < 1 / 3 := by dsimp only [η]; linarith
  have hη_pos : 0 < η := (cubicAlpha1_nonneg two_pos hc₀ hc_adm).trans_lt hη_gt
  have hex_entry : ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀, (fun k ↦ U k t) ∈ ensembleBall η := by
    rcases eq_or_lt_of_le (ensembleDiam_nonneg H) with hDH_zero | hDH_pos
    · have hH_const : ∀ i j : Fin N, H i = H j := fun i j ↦ by
        have h1 := frobNorm_sub_le_ensembleDiam H i j
        rw [← hDH_zero] at h1
        exact sub_eq_zero.mp (frobNorm_eq_zero.mp (le_antisymm h1 (frobNorm_nonneg _)))
      cases N with
      | zero =>
        refine ⟨0, le_rfl, fun _ _ ↦ mem_ensembleBall_iff.2 ?_⟩
        simpa [ensembleDiam_def] using hη_pos
      | succ m =>
        have hU0_lt_sqrt2 : ensembleDiam (fun k ↦ U k 0) < Real.sqrt 2 := by
          have hα₂_le : cubicAlpha2 2 c ≤ Real.sqrt 2 := cubicAlpha2_le_sqrt two_pos hc₀ hc_adm
          exact (mem_ensembleBall_iff.1 hinit).trans_le hα₂_le
        let H₀ := H 0
        have hH₀ : H₀.IsHermitian := hH 0
        let V : Fin (m + 1) → ℝ → Matrix (Fin d) (Fin d) ℂ :=
          fun i t ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H₀) * U i t
        have hV_sol : IsContinuousLoheMatrixSol (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) κ V := by
          have hHeq : H = fun _ ↦ H₀ := funext fun k ↦ hH_const k 0
          rw [hHeq] at hU
          exact (isContinuousLoheMatrixSol_exp_I_smul_mul hH₀ hU hU₀).1
        have hV₀ : ∀ k, V k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦ by
          simpa [V] using hU₀ k
        have hV_init : (fun k ↦ V k 0) ∈ ensembleBall (Real.sqrt 2) := by
          simpa [V] using mem_ensembleBall_iff.2 hU0_lt_sqrt2
        have hDH_zero_mat :
            ensembleDiam (fun _ : Fin (m + 1) ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
          simp [ensembleDiam_def]
        obtain ⟨_, _, _, _, _, hlim⟩ :=
          prop22_homog_diam_tendsto_zero (fun _ ↦ Matrix.isHermitian_zero)
            hDH_zero_mat hκ hV_sol hV₀ hV_init
        obtain ⟨T₁, hT₁⟩ := (hlim.eventually (Iio_mem_nhds hη_pos)).exists_forall_of_atTop
        refine ⟨max T₁ 0, le_max_right _ _, fun t ht ↦ mem_ensembleBall_iff.2 ?_⟩
        have hE_u : NormedSpace.exp ((Complex.I * (t : ℂ)) • H₀) ∈
            Matrix.unitaryGroup (Fin d) ℂ := by
          have h1 : (Complex.I * (t : ℂ)) • H₀ = -(Complex.I * ((-t : ℝ) : ℂ)) • H₀ := by
            push_cast; simp
          rw [h1]; exact exp_neg_I_smul_mem_unitaryGroup hH₀ (-t)
        have hdiam_eq : ensembleDiam (fun k ↦ U k t) = ensembleDiam (fun k ↦ V k t) := by
          rw [ensembleDiam_def, ensembleDiam_def]
          split_ifs with hne
          · refine Finset.sup'_congr hne rfl fun p _ ↦ ?_
            dsimp only [V]
            rw [← Matrix.mul_sub, frobNorm_unitary_mul hE_u]
          · rfl
        rw [hdiam_eq]
        exact hT₁ t ((le_max_left T₁ 0).trans ht)
    · obtain ⟨κ_e, hκ_e_gt, hκ_e_lt, hD₀_lt⟩ :=
        exists_kappa_e_of_lt_alpha2 hDH_pos hκ hDH (mem_ensembleBall_iff.1 hinit)
      obtain ⟨T₀, hT₀_nn, hT₀_lt⟩ :=
        finite_time_entry_continuousLohe hH hDH_pos hκ_e_gt hκ_e_lt hU hU₀
          (mem_ensembleBall_iff.2 hD₀_lt) ⟨hη_gt, hη_lt⟩
      exact ⟨T₀, hT₀_nn, fun t ht ↦ mem_ensembleBall_iff.2 (hT₀_lt t ht)⟩
  obtain ⟨T₀, hT₀_nonneg, hT₀_ball⟩ := hex_entry
  let α' : ℝ := (η + 1 / 3) / 2
  have hα'_gt_η : η < α' := by dsimp only [α']; linarith
  have hα'_lt_third : α' < 1 / 3 := by dsimp only [α']; linarith
  have hα'_pos : 0 < α' := hη_pos.trans hα'_gt_η
  have hα'_eval : c < 2 * α' - α' ^ 3 := by
    have h1 := cubic_eval_eq_prod two_pos hc₀ hc_adm (x := α')
    have hα₂_gt : 1 / 3 < cubicAlpha2 2 c := by
      have h13 : (1 / 3 : ℝ) < Real.sqrt (2 / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact h13.trans (sqrt_div_three_lt_cubicAlpha2 two_pos hc₀ hc_adm)
    have hα₃_neg : cubicAlpha3 2 c < 0 := cubicAlpha3_neg two_pos hc₀ hc_adm
    have hprod_pos : 0 < (α' - cubicAlpha1 2 c) * (cubicAlpha2 2 c - α') * (α' - cubicAlpha3 2 c) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hm_cont : Continuous (fun h : ℝ ↦ mFn (κ * h)) :=
    continuous_mFn.comp (continuous_const.mul continuous_id)
  have hΛ_cont : Continuous (fun h : ℝ ↦ lambdaFn (κ * h) * α' - α' ^ 3) :=
    ((continuous_lambdaFn.comp (continuous_const.mul continuous_id)).mul continuous_const).sub
      continuous_const
  have hm0 : (α' + 1 / 3) / 2 < mFn (κ * 0) := by rw [mul_zero, mFn_zero]; linarith
  have hΛ0 : c < lambdaFn (κ * 0) * α' - α' ^ 3 := by rw [mul_zero, lambdaFn_zero]; exact hα'_eval
  obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := Metric.continuousAt_iff.1 (hm_cont.continuousAt (x := 0))
    ((1 / 3 - α') / 2) (by linarith)
  obtain ⟨δ_Λ, hδ_Λ_pos, hδ_Λ⟩ := Metric.continuousAt_iff.1 (hΛ_cont.continuousAt (x := 0))
    ((2 * α' - α' ^ 3 - c) / 2) (by linarith)
  obtain ⟨K₂, L, hK₂, hL, hgron⟩ := frobNorm_dlmBFlow_sub_continuous_le hH hU hU₀
  obtain ⟨K₂', hK₂', hlte⟩ := frobNorm_dlmBStep_sub_continuous_le hH hU hU₀
  obtain ⟨M_T, hM_T_eq⟩ : ∃ x : ℝ, x = (K₂ / L) * (Real.exp (L * (T₀ + 1)) - 1) := ⟨_, rfl⟩
  have hM_T_nonneg : 0 ≤ M_T := hM_T_eq ▸ mul_nonneg (div_nonneg hK₂ hL.le)
    (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hL.le (by linarith))))
  obtain ⟨c₀, hc₀_eq⟩ : ∃ x : ℝ, x = 3 * κ * ((1 / 3 - α') / 2) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  let h₁ : ℝ := min (min (min δ_m δ_Λ) (min 1 (betaOne / κ)))
    (min ((α' - η) / (2 * M_T + 1)) (1 / (2 * c₀)))
  have hh₁_pos : 0 < h₁ := by
    have h1 : 0 < betaOne / κ := div_pos betaOne_pos hκ
    have h2 : 0 < (α' - η) / (2 * M_T + 1) := div_pos (by linarith) (by linarith)
    have h3 : 0 < 1 / (2 * c₀) := div_pos one_pos (by positivity)
    exact lt_min (lt_min (lt_min hδ_m_pos hδ_Λ_pos) (lt_min zero_lt_one h1)) (lt_min h2 h3)
  refine ⟨h₁, hh₁_pos, M_T, hM_T_nonneg, c₀, hc₀_pos, K₂', hK₂', α', fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_lt_δm : h < δ_m := hh.2.trans_le
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hh_lt_δΛ : h < δ_Λ := hh.2.trans_le
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hh_le_one : h ≤ 1 := hh.2.le.trans
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hh_lt_β₁ : κ * h < betaOne := by
    have h1 : h < betaOne / κ := hh.2.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    rwa [lt_div_iff₀' hκ] at h1
  have hh_lt_ball : h < (α' - η) / (2 * M_T + 1) := hh.2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hh_lt_c₀ : c₀ * h < 1 := by
    have h1 : h < 1 / (2 * c₀) := hh.2.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  have hm_ge : (α' + 1 / 3) / 2 < mFn (κ * h) := by
    have hdist : dist h 0 < δ_m := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hh_pos] using hh_lt_δm
    have h1 := hδ_m hdist
    rw [Real.dist_eq, mul_zero, mFn_zero, abs_lt] at h1
    linarith [h1.1]
  have hΛ_ev : c < lambdaFn (κ * h) * α' - α' ^ 3 := by
    have hdist : dist h 0 < δ_Λ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hh_pos] using hh_lt_δΛ
    have h1 := hδ_Λ hdist
    rw [Real.dist_eq, mul_zero, lambdaFn_zero, abs_lt] at h1
    linarith [h1.1]
  have hβ₀ : 0 < κ * h := mul_pos hκ hh_pos
  have hβ_zero : κ * h < betaZero := hh_lt_β₁.trans betaOne_lt_betaZero
  have hΛ_pos : 0 < lambdaFn (κ * h) := (lambdaFn_pos_iff hβ₀.le).2 hβ_zero
  have hα'_lt_M : α' < mFn (κ * h) := by linarith
  have hα'_lt_sqrt : α' < Real.sqrt (lambdaFn (κ * h) / 3) :=
    hα'_lt_M.trans (mFn_lt_sqrt_lambdaFn_div_three hβ₀.le hh_lt_β₁)
  have hc_adm_h : c < 2 * (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2) := by
    set Λh := lambdaFn (κ * h)
    have hmono : Λh * α' - α' ^ 3 <
        Λh * Real.sqrt (Λh / 3) - Real.sqrt (Λh / 3) ^ 3 :=
      strictMonoOn_cubicDepressed hΛ_pos.le
        (Set.mem_Icc.2 ⟨hα'_pos.le, hα'_lt_sqrt.le⟩)
        (Set.mem_Icc.2 ⟨Real.sqrt_nonneg _, le_rfl⟩) hα'_lt_sqrt
    have hsq : Real.sqrt (Λh / 3) ^ 2 = Λh / 3 := Real.sq_sqrt (by positivity)
    have hcube : Real.sqrt (Λh / 3) ^ 3 = (Λh / 3) * Real.sqrt (Λh / 3) := by
      rw [pow_succ, hsq]
    have hrpow : (Λh / 3) ^ ((3 : ℝ) / 2) = (Λh / 3) * Real.sqrt (Λh / 3) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hmax : Λh * Real.sqrt (Λh / 3) - Real.sqrt (Λh / 3) ^ 3 =
        2 * (Λh / 3) ^ ((3 : ℝ) / 2) := by
      rw [hcube, hrpow]; ring
    exact hΛ_ev.trans (hmono.trans_eq hmax)
  have hDH_h : ensembleDiam H / κ < (lambdaFn (κ * h) / 3) ^ ((3 : ℝ) / 2) := by
    have : c = 2 * (ensembleDiam H / κ) := by dsimp only [c]; ring
    linarith
  have hα₁_lt_α' : cubicAlpha1 (lambdaFn (κ * h)) c < α' :=
    cubicAlpha1_lt_of_lt_eval hΛ_pos hc₀ hα'_pos.le hα'_lt_sqrt.le hΛ_ev
  have hα'_lt_α₂ : α' < cubicAlpha2 (lambdaFn (κ * h)) c :=
    hα'_lt_sqrt.trans (sqrt_div_three_lt_cubicAlpha2 hΛ_pos hc₀ hc_adm_h)
  let N₀ : ℕ := Nat.ceil (T₀ / h)
  have hN₀_ge : T₀ ≤ (N₀ : ℝ) * h := by
    have h1 : T₀ / h ≤ (N₀ : ℝ) := Nat.le_ceil (T₀ / h)
    rwa [div_le_iff₀ hh_pos] at h1
  have hN₀_le : (N₀ : ℝ) * h ≤ T₀ + 1 := by
    have h1 : (N₀ : ℝ) < T₀ / h + 1 := Nat.ceil_lt_add_one (div_nonneg hT₀_nonneg hh_pos.le)
    have h2 : (N₀ : ℝ) * h < T₀ + h := by
      have := (mul_lt_mul_of_pos_right h1 hh_pos)
      rw [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
      exact this
    linarith
  have hpre : ∀ n ≤ N₀, ∀ i : Fin N,
      frobNorm (dlmBFlow H κ h (fun k ↦ U k 0) n i - U i ((n : ℝ) * h)) ≤ M_T * h := by
    intro n hn i
    have hnh_le : (n : ℝ) * h ≤ T₀ + 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hh_pos.le).trans hN₀_le
    have hexp_le : Real.exp (L * ((n : ℝ) * h)) - 1 ≤ Real.exp (L * (T₀ + 1)) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnh_le hL.le)) 1
    have h1 := hgron h ⟨hh_pos.le, hh_le_one⟩ n i
    rw [hM_T_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (div_nonneg hK₂ hL.le)) hh_pos.le)
  have hpre_rel : ∀ n ≤ N₀,
      relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)) ≤
        2 * M_T * h := fun n hn ↦ by
    have hnh : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    have h1 := relPosDist_le_two_mul_of_frobNorm_le
      (dlmBFlow_mem_unitaryGroup hH hU₀ n)
      (fun k ↦ hU.mem_unitaryGroup hH hU₀ k hnh)
      (mul_nonneg hM_T_nonneg hh_pos.le) (hpre n hn)
    linarith
  have hN₀_ball : dlmBFlow H κ h (fun k ↦ U k 0) N₀ ∈ closedEnsembleBall α' := by
    rw [mem_closedEnsembleBall_iff]
    have h1 := ensembleDiam_le_add_two_mul_of_frobNorm_le
      (mul_nonneg hM_T_nonneg hh_pos.le) (hpre N₀ le_rfl)
    have h2 : ensembleDiam (fun k ↦ U k ((N₀ : ℝ) * h)) < η :=
      mem_ensembleBall_iff.1 (hT₀_ball ((N₀ : ℝ) * h) hN₀_ge)
    have h3 : 2 * (M_T * h) < α' - η := by
      have hlt := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * M_T + 1)).1 hh_lt_ball
      nlinarith
    linarith
  have hpost_ball_disc : ∀ m : ℕ,
      dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + m) ∈ closedEnsembleBall α' := fun m ↦ by
    rw [dlmBFlow_add]
    exact dlmBFlow_mem_closedEnsembleBall_of_ge_alpha1 hH hκ hh_pos hβ_zero hDH_h
      hα₁_lt_α'.le hα'_lt_α₂.le (dlmBFlow_mem_unitaryGroup hH hU₀ N₀) hN₀_ball m
  have hpost_ball_cont : ∀ m : ℕ,
      (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)) ∈ closedEnsembleBall α' := fun m ↦ by
    have ht : T₀ ≤ ((N₀ + m : ℕ) : ℝ) * h := by
      have hle : (N₀ : ℝ) ≤ ((N₀ + m : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_right N₀ m)
      exact hN₀_ge.trans (mul_le_mul_of_nonneg_right hle hh_pos.le)
    exact mem_closedEnsembleBall_iff.2
      ((mem_ensembleBall_iff.1 (hT₀_ball _ ht)).trans hα'_gt_η).le
  have hC_le : Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α')) ≤ 1 - c₀ * h := by
    have h1 : 1 - 6 * (κ * h) * (mFn (κ * h) - α') ≤ (1 - c₀ * h) ^ 2 := by
      have hlin : 3 * (1 / 3 - α') ≤ 6 * (mFn (κ * h) - α') := by linarith
      have hmul : (κ * h) * (3 * (1 / 3 - α')) ≤ (κ * h) * (6 * (mFn (κ * h) - α')) :=
        mul_le_mul_of_nonneg_left hlin hβ₀.le
      have h2 : 2 * c₀ * h ≤ 6 * (κ * h) * (mFn (κ * h) - α') := by
        have heq : 2 * c₀ * h = (κ * h) * (3 * (1 / 3 - α')) := by rw [hc₀_eq]; ring
        linarith
      have hsq_eq : (1 - c₀ * h) ^ 2 = 1 - 2 * c₀ * h + (c₀ * h) ^ 2 := by ring
      linarith [sq_nonneg (c₀ * h)]
    exact Real.sqrt_le_iff.2 ⟨by linarith, h1⟩
  exact ⟨hh_le_one, hh_lt_c₀, hβ₀, hh_lt_β₁, hα'_pos, hα'_lt_M, hlte, hC_le, N₀,
    hpre_rel, hpost_ball_disc, hpost_ball_cont⟩

/-- **Theorem 6.6(ii) (sharp `\beta \to 0^+` limit version)** (`\label{T6.2}`, `(D-15)`,
`main.tex:1396–1417`): under `\mathcal{D}(\mathcal{H}) / \kappa < 17 / 54` and
`\mathcal{U}^0 \in \mathcal{B}(\alpha_2(2, 2 \mathcal{D}(\mathcal{H}) / \kappa))`, the discrete
Model B solution `\mathcal{U}^h(n)` converges uniformly in `n \in \mathbb{N}` at rate `O(h)` to
the continuous Lohe matrix solution `\mathcal{U}(n h)` as `h \to 0^+`. -/
theorem dlmBFlow_uniform_in_time_convergence_of_limit
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ : ℝ} (hκ : 0 < κ) (hDH : ensembleDiam H / κ < 17 / 54)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / κ))) :
    (∃ h₁ > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ n : ℕ,
      relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)) ≤ C' * h) ∧
    Tendsto (fun h : ℝ ↦
        ⨆ n : ℕ, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)))
      (𝓝[>] 0) (𝓝 0) ∧
    Filter.limsup (fun h : ℝ ↦
        ⨆ n : ℕ, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)))
      (𝓝[>] 0) = 0 := by
  obtain ⟨h₁, hh₁_pos, M_T, hM_T_nonneg, c₀, hc₀_pos, K₂', hK₂', α', hbounds⟩ :=
    dlmBFlow_uniform_entry_bounds hH hκ hDH hU hU₀ hinit
  obtain ⟨B, hB_eq⟩ : ∃ x : ℝ, x = 2 * M_T + 2 * K₂' / c₀ := ⟨_, rfl⟩
  have hB_nonneg : 0 ≤ B :=
    hB_eq ▸ add_nonneg (by positivity) (div_nonneg (by positivity) hc₀_pos.le)
  have hmain : ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ n : ℕ,
      relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)) ≤ B * h := by
    intro h hh
    have hh_pos : 0 < h := hh.1
    obtain ⟨hh_le_one, hh_lt_c₀, hβ₀, hh_lt_β₁, _, _, hlte, hC_le, N₀,
      hpre_rel, hpost_ball_disc, hpost_ball_cont⟩ := hbounds h hh
    have hpost : ∀ m : ℕ,
        relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + m))
          (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)) ≤ B * h := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.add_zero]
        exact (hpre_rel N₀ le_rfl).trans (by
          have : 2 * M_T ≤ B := by
            rw [hB_eq]; linarith [div_nonneg (mul_nonneg zero_le_two hK₂') hc₀_pos.le]
          exact mul_le_mul_of_nonneg_right this hh_pos.le)
      | succ m ih =>
        cases N with
        | zero =>
          simp only [relPosDist_def]
          exact mul_nonneg hB_nonneg hh_pos.le
        | succ p =>
          have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
          have htm : 0 ≤ ((N₀ + m : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
          have hcast : ((N₀ + (m + 1) : ℕ) : ℝ) * h = ((N₀ + m : ℕ) : ℝ) * h + h := by
            push_cast; ring
          have htri := relPosDist_triangle
            (dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + (m + 1)))
            (dlmBStep H κ h (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)))
            (fun k ↦ U k (((N₀ + (m + 1) : ℕ) : ℝ) * h))
          have hcontr := relPosDist_dlmBStep_le hH
            (dlmBFlow_mem_unitaryGroup hH hU₀ (N₀ + m))
            (fun k ↦ hU.mem_unitaryGroup hH hU₀ k htm)
            hβ₀.le (by linarith [betaOne_lt_quarter])
            (mem_closedEnsembleBall_iff.1 (hpost_ball_disc m))
            (mem_closedEnsembleBall_iff.1 (hpost_ball_cont m))
          have hstep_disc : dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + (m + 1)) =
              dlmBStep H κ h (dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + m)) := by
            rw [show N₀ + (m + 1) = (N₀ + m) + 1 by omega, dlmBFlow_succ]
          have hterm1 : relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + (m + 1)))
              (dlmBStep H κ h (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h))) ≤
              (1 - c₀ * h) * (B * h) := by
            rw [hstep_disc]
            calc relPosDist (dlmBStep H κ h (dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + m)))
                    (dlmBStep H κ h (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)))
                ≤ Real.sqrt (1 - 6 * (κ * h) * (mFn (κ * h) - α')) *
                    relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) (N₀ + m))
                      (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)) := hcontr
              _ ≤ (1 - c₀ * h) * (B * h) :=
                  mul_le_mul hC_le ih (relPosDist_nonneg _ _) (by linarith)
          have hterm2 : relPosDist (dlmBStep H κ h (fun k ↦ U k (((N₀ + m : ℕ) : ℝ) * h)))
              (fun k ↦ U k (((N₀ + (m + 1) : ℕ) : ℝ) * h)) ≤ 2 * K₂' * h ^ 2 := by
            rw [hcast]
            have h1 := relPosDist_le_two_mul_of_frobNorm_le
              (dlmBStep_mem_unitaryGroup hH (fun k ↦ hU.mem_unitaryGroup hH hU₀ k htm))
              (fun k ↦ hU.mem_unitaryGroup hH hU₀ k (by linarith))
              (mul_nonneg hK₂' (sq_nonneg h))
              (hlte (((N₀ + m : ℕ) : ℝ) * h) htm h ⟨hh_pos.le, hh_le_one⟩)
            linarith
          have halg : (1 - c₀ * h) * (B * h) + 2 * K₂' * h ^ 2 ≤ B * h := by
            have hcB : c₀ * B = 2 * c₀ * M_T + 2 * K₂' := by
              rw [hB_eq]; field_simp [hc₀_pos.ne']
            nlinarith [mul_nonneg hc₀_pos.le hM_T_nonneg, sq_nonneg h]
          linarith
    intro n
    rcases le_or_gt n N₀ with hn | hn
    · exact (hpre_rel n hn).trans (by
        have : 2 * M_T ≤ B := by
          rw [hB_eq]; linarith [div_nonneg (mul_nonneg zero_le_two hK₂') hc₀_pos.le]
        exact mul_le_mul_of_nonneg_right this hh_pos.le)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.le
      exact hpost m
  have htend : Tendsto (fun h : ℝ ↦
      ⨆ n : ℕ, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)))
      (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun h : ℝ ↦ B * h) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ B * h) := continuous_const.mul continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hupper
    · refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2
        ⟨h₁, hh₁_pos, fun h hh hpos ↦ ?_⟩)
      have hh_mem : h ∈ Ioo (0 : ℝ) h₁ := ⟨hpos, by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hh; exact hh⟩
      have hbdd : BddAbove (Set.range fun n : ℕ ↦
          relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h))) :=
        ⟨B * h, by rintro _ ⟨n, rfl⟩; exact hmain h hh_mem n⟩
      exact le_ciSup_of_le hbdd 0 (relPosDist_nonneg _ _)
    · refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2
        ⟨h₁, hh₁_pos, fun h hh hpos ↦ ?_⟩)
      have hh_mem : h ∈ Ioo (0 : ℝ) h₁ := ⟨hpos, by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hh; exact hh⟩
      exact ciSup_le fun n ↦ hmain h hh_mem n
  exact ⟨⟨h₁, hh₁_pos, B, hB_nonneg, hmain⟩, htend, htend.limsup_eq⟩

/-- **Theorem 6.6(ii)** (`\label{T6.2}`, `(D-15)`, `main.tex:1396–1417`): under the hypotheses of
Theorem 6.6 at some reference step `h_0 > 0` (`0 < \kappa h_0 < \beta_1`,
`\mathcal{D}(\mathcal{H}) / \kappa < \frac{1}{2}(\Lambda(\kappa h_0) M(\kappa h_0) -
M(\kappa h_0)^3)`, `\mathcal{U}^0 \in \mathcal{B}(\alpha_2)`), the discrete Model B solution
`\mathcal{U}^h(n)` converges uniformly in time to the continuous Lohe matrix solution
`\mathcal{U}(n h)` as `h \to 0^+`. -/
theorem dlmBFlow_uniform_in_time_convergence
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ h₀ : ℝ} (hκ : 0 < κ) (hh₀ : 0 < h₀) (hβ : κ * h₀ < betaOne)
    (hDH : ensembleDiam H / κ <
      (1 / 2) * (lambdaFn (κ * h₀) * mFn (κ * h₀) - mFn (κ * h₀) ^ 3))
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈
      ensembleBall (cubicAlpha2 (lambdaFn (κ * h₀)) (2 * ensembleDiam H / κ))) :
    (∃ h₁ > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ n : ℕ,
      relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)) ≤ C' * h) ∧
    Tendsto (fun h : ℝ ↦
        ⨆ n : ℕ, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)))
      (𝓝[>] 0) (𝓝 0) ∧
    Filter.limsup (fun h : ℝ ↦
        ⨆ n : ℕ, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)))
      (𝓝[>] 0) = 0 := by
  have hβ₀ : 0 < κ * h₀ := mul_pos hκ hh₀
  have hβ_zero : κ * h₀ < betaZero := hβ.trans betaOne_lt_betaZero
  have hΛ_pos : 0 < lambdaFn (κ * h₀) := (lambdaFn_pos_iff hβ₀.le).2 hβ_zero
  have hΛ_le : lambdaFn (κ * h₀) ≤ 2 := by
    have h1 := strictAntiOn_lambdaFn.antitoneOn (mem_Ici.2 le_rfl) hβ₀.le hβ₀.le
    rwa [lambdaFn_zero] at h1
  have hM_pos : 0 < mFn (κ * h₀) := (mFn_pos_iff hβ₀.le).2 hβ
  have hM_le : mFn (κ * h₀) ≤ 1 / 3 := by
    have h1 := strictAntiOn_mFn.antitoneOn (mem_Ici.2 le_rfl) hβ₀.le hβ₀.le
    rwa [mFn_zero] at h1
  have hM_lt_sqrt : mFn (κ * h₀) < Real.sqrt (lambdaFn (κ * h₀) / 3) :=
    mFn_lt_sqrt_lambdaFn_div_three hβ₀.le hβ
  have hDH_lim : ensembleDiam H / κ < 17 / 54 := by
    have h1 : lambdaFn (κ * h₀) * mFn (κ * h₀) - mFn (κ * h₀) ^ 3 ≤
        2 * mFn (κ * h₀) - mFn (κ * h₀) ^ 3 := by nlinarith
    have h2 : 2 * mFn (κ * h₀) - mFn (κ * h₀) ^ 3 ≤ 2 * (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 3 := by
      have h13_le : (1 / 3 : ℝ) ≤ Real.sqrt (2 / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact (strictMonoOn_cubicDepressed (by norm_num : (0 : ℝ) ≤ 2)).monotoneOn
        (Set.mem_Icc.2 ⟨hM_pos.le, hM_le.trans h13_le⟩)
        (Set.mem_Icc.2 ⟨by norm_num, h13_le⟩) hM_le
    linarith
  have hc_adm_β : 2 * ensembleDiam H / κ < 2 * (lambdaFn (κ * h₀) / 3) ^ ((3 : ℝ) / 2) := by
    set Λ₀ := lambdaFn (κ * h₀)
    have hmono := strictMonoOn_cubicDepressed hΛ_pos.le (Set.mem_Icc.2 ⟨hM_pos.le, hM_lt_sqrt.le⟩)
      (Set.mem_Icc.2 ⟨Real.sqrt_nonneg _, le_rfl⟩) hM_lt_sqrt
    have hsq : Real.sqrt (Λ₀ / 3) ^ 2 = Λ₀ / 3 := Real.sq_sqrt (by positivity)
    have hcube : Real.sqrt (Λ₀ / 3) ^ 3 = (Λ₀ / 3) * Real.sqrt (Λ₀ / 3) := by
      rw [pow_succ, hsq]
    have hrpow : (Λ₀ / 3) ^ ((3 : ℝ) / 2) = (Λ₀ / 3) * Real.sqrt (Λ₀ / 3) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hmax : Λ₀ * Real.sqrt (Λ₀ / 3) - Real.sqrt (Λ₀ / 3) ^ 3 =
        2 * (Λ₀ / 3) ^ ((3 : ℝ) / 2) := by
      rw [hcube, hrpow]; ring
    have hc_eq : 2 * ensembleDiam H / κ = 2 * (ensembleDiam H / κ) := by ring
    linarith
  have hinit_lim : (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / κ)) := by
    rw [mem_ensembleBall_iff] at hinit ⊢
    exact hinit.trans_le (cubicAlpha2_mono_lambda hΛ_pos hΛ_le
      (div_nonneg (mul_nonneg zero_le_two (ensembleDiam_nonneg H)) hκ.le) hc_adm_β)
  exact dlmBFlow_uniform_in_time_convergence_of_limit hH hκ hDH_lim hU hU₀ hinit_lim

private theorem exists_continuousLohe_thm62_data :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (κ h₀ : ℝ)
      (U : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (H k).IsHermitian) ∧ 0 < ensembleDiam H ∧
      κ = 1 ∧ 0 < κ ∧ 0 < h₀ ∧ κ * h₀ = 1 / 16 ∧ κ * h₀ < betaOne ∧
      ensembleDiam H < 1 / 8 ∧
      IsContinuousLoheMatrixSol H κ U ∧
      (∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      frobNorm (U 0 0 - U 1 0) ^ 2 = 8 * (100 / 2501 : ℝ) ^ 2 := by
  let a : ℝ := 2499 / 2501
  let b : ℝ := 100 / 2501
  let z : ℂ := ⟨a, -b⟩
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.diagonal ![z, star z], Matrix.diagonal ![star z, z]]
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a * b : ℂ), -(a * b : ℂ)]
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![H₀, -H₀]
  let U : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun i _ ↦ U₀ i
  let κ : ℝ := 1
  let h₀ : ℝ := 1 / 16
  have hpyth : a ^ 2 + b ^ 2 = 1 := by dsimp only [a, b]; norm_num
  have hzz : z * star z = 1 := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> linarith
  have hzz' : star z * z = 1 := by rw [mul_comm]; exact hzz
  have hzz_conj : z * (starRingEnd ℂ) z = 1 := hzz
  have hzz'_conj : (starRingEnd ℂ) z * z = 1 := hzz'
  have hH : ∀ k, (H k).IsHermitian := fun k ↦ by
    fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [H, H₀]
  have hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦ by
    rw [Matrix.mem_unitaryGroup_iff]
    fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [U, U₀, Matrix.mul_apply, hzz_conj, hzz'_conj]
  have hΔ0 : skewCoupling U₀ 0 = Matrix.diagonal
      ![((a * b : ℝ) : ℂ) * Complex.I, -((a * b : ℝ) : ℂ) * Complex.I] := by
    rw [skewCoupling_eq_sum]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [U₀, Fin.sum_univ_two, z, Complex.ext_iff] <;> norm_num
  have hΔ1 : skewCoupling U₀ 1 = -Matrix.diagonal
      ![((a * b : ℝ) : ℂ) * Complex.I, -((a * b : ℝ) : ℂ) * Complex.I] := by
    rw [skewCoupling_eq_sum]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [U₀, Fin.sum_univ_two, z, Complex.ext_iff] <;> norm_num
  have hsol : IsContinuousLoheMatrixSol H κ U := by
    open scoped Matrix.Norms.Frobenius in
    refine isContinuousLoheMatrixSol_iff.2 ⟨fun _ ↦ continuousOn_const, fun i t _ ↦ ?_⟩
    have hrhs : (-(Complex.I) • H i +
        ((κ : ℝ) : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t = 0 := by
      have hU_eq : (fun k ↦ U k t) = U₀ := rfl
      rw [hU_eq]
      fin_cases i
      · change (-(Complex.I) • H 0 + ((κ : ℝ) : ℂ) • skewCoupling U₀ 0) * U₀ 0 = 0
        rw [show H 0 = H₀ from rfl, hΔ0, show κ = 1 from rfl, Complex.ofReal_one, one_smul]
        have hzero : -(Complex.I) • H₀ + Matrix.diagonal
            ![((a * b : ℝ) : ℂ) * Complex.I, -((a * b : ℝ) : ℂ) * Complex.I] = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [H₀, mul_comm]
        rw [hzero, Matrix.zero_mul]
      · change (-(Complex.I) • H 1 + ((κ : ℝ) : ℂ) • skewCoupling U₀ 1) * U₀ 1 = 0
        rw [show H 1 = -H₀ from rfl, hΔ1, show κ = 1 from rfl, Complex.ofReal_one, one_smul]
        have hzero : -(Complex.I) • (-H₀) + -Matrix.diagonal
            ![((a * b : ℝ) : ℂ) * Complex.I, -((a * b : ℝ) : ℂ) * Complex.I] = 0 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [H₀, mul_comm]
        rw [hzero, Matrix.zero_mul]
    rw [hrhs]; exact hasDerivAt_const t (U₀ i)
  have hH01 : frobNorm (H 0 - H 1) ^ 2 = 8 * (a * b) ^ 2 := by
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul]
    simp [H, H₀, Matrix.trace, Fin.sum_univ_two]; ring
  have hDH_sq : ensembleDiam H ^ 2 = 8 * (a * b) ^ 2 := by
    have h01 : frobNorm (H 0 - H 1) ≤ ensembleDiam H := frobNorm_sub_le_ensembleDiam H 0 1
    have hle : ensembleDiam H ≤ frobNorm (H 0 - H 1) := by
      rw [ensembleDiam_le_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [frobNorm_sub_rev]
    rw [le_antisymm hle h01, hH01]
  have hDH_pos : 0 < ensembleDiam H := by
    have hsq : 0 < ensembleDiam H ^ 2 := by rw [hDH_sq]; dsimp only [a, b]; norm_num
    nlinarith [ensembleDiam_nonneg H]
  have hDH_lt : ensembleDiam H < 1 / 8 := by
    have hsq : ensembleDiam H ^ 2 < (1 / 8 : ℝ) ^ 2 := by rw [hDH_sq]; dsimp only [a, b]; norm_num
    exact (sq_lt_sq₀ (ensembleDiam_nonneg H) (by norm_num)).1 hsq
  have hβ_one : κ * h₀ < betaOne := by simpa [κ, h₀] using one_div_sixteen_lt_betaOne
  have hU01_sq : frobNorm (U 0 0 - U 1 0) ^ 2 = 8 * b ^ 2 := by
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul]
    simp [U, U₀, Matrix.trace, Fin.sum_univ_two, z]
    ring
  exact ⟨H, κ, h₀, U, hH, hDH_pos, rfl, by norm_num, by norm_num, by norm_num [κ, h₀],
    hβ_one, hDH_lt, hsol, hU₀, hU01_sq⟩

/-- Concrete non-degenerate `d = 2, N = 2` non-vacuity witness jointly satisfying all hypotheses
and conclusions of Proposition 6.2, Theorem 6.4, and
Theorem 6.6(i)–(ii). -/
theorem exists_dlmBFlow_thm62_witness :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (κ h₀ : ℝ)
      (U : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (H k).IsHermitian) ∧ 0 < ensembleDiam H ∧
      0 < κ ∧ 0 < h₀ ∧ κ * h₀ < betaOne ∧
      ensembleDiam H / κ <
        (1 / 2) * (lambdaFn (κ * h₀) * mFn (κ * h₀) - mFn (κ * h₀) ^ 3) ∧
      IsContinuousLoheMatrixSol H κ U ∧
      (∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (fun k ↦ U k 0) ∈
        ensembleBall (cubicAlpha2 (lambdaFn (κ * h₀)) (2 * ensembleDiam H / κ)) ∧
      ExhibitsDiscreteStateLocking (dlmBFlow H κ h₀ (fun k ↦ U k 0)) ∧
      Tendsto (fun h : ℝ ↦
          ⨆ n : ℕ, relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨H, κ, h₀, U, hH, hDH_pos, hκ1, hκ, hh₀, hκh₀, hβ_one, hDH_lt, hsol, hU₀, hU01_sq⟩ :=
    exists_continuousLohe_thm62_data
  obtain ⟨Λ₀, hΛ₀_eq⟩ : ∃ x : ℝ, x = lambdaFn (κ * h₀) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀_eq⟩ : ∃ x : ℝ, x = mFn (κ * h₀) := ⟨_, rfl⟩
  have hΛ_ge : (3 / 2 : ℝ) ≤ Λ₀ := by
    have hlam_eq : lambdaFn (1 / 16 : ℝ) = 4 - Real.exp (1 / 8) - 8 * (Real.exp (1 / 8) - 1) := by
      rw [lambdaFn_of_ne_zero (by norm_num)]; ring_nf
    have hexp_le : Real.exp (1 / 8 : ℝ) ≤ 1.15 := by
      have h1 := Real.exp_bound (x := (1 / 8 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      norm_num at h1; linarith [h1.2]
    rw [hΛ₀_eq, hκh₀, hlam_eq]; linarith
  have hm_ge : (21 / 96 : ℝ) ≤ m₀ := by
    have h1 := mFn_ge_one_third_sub (mul_nonneg hκ.le hh₀.le) hκh₀.le
    rw [hm₀_eq]; linarith
  have hm_le : m₀ ≤ 1 / 3 := by
    have h1 := strictAntiOn_mFn.antitoneOn (mem_Ici.2 le_rfl)
      (mul_nonneg hκ.le hh₀.le) (mul_nonneg hκ.le hh₀.le)
    rw [mFn_zero] at h1
    rw [hm₀_eq]; exact h1
  have hDH_thresh : ensembleDiam H / κ < (1 / 2) * (Λ₀ * m₀ - m₀ ^ 3) := by
    have hm_nn : 0 ≤ m₀ := by linarith
    have hprod : (3 / 2 : ℝ) * (21 / 96) ≤ Λ₀ * m₀ :=
      mul_le_mul hΛ_ge hm_ge (by norm_num) (by linarith)
    have hsq_m : m₀ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self hm_nn hm_le
    have hcube : m₀ ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by
      have h1 : m₀ ^ 2 * m₀ ≤ (1 / 3 : ℝ) ^ 2 * (1 / 3) :=
        mul_le_mul hsq_m hm_le hm_nn (by norm_num)
      linarith [show m₀ ^ 3 = m₀ ^ 2 * m₀ by ring,
        show ((1 / 3 : ℝ) ^ 3) = (1 / 3 : ℝ) ^ 2 * (1 / 3) by norm_num]
    have hdiv : ensembleDiam H / κ < 1 / 8 := by
      rw [hκ1, div_one]; exact hDH_lt
    linarith
  have hDU₀_lt : ensembleDiam (fun k ↦ U k 0) < Real.sqrt (Λ₀ / 3) := by
    have hle : ensembleDiam (fun k ↦ U k 0) ≤ frobNorm (U 0 0 - U 1 0) := by
      rw [ensembleDiam_le_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [frobNorm_sub_rev]
    have hsq : frobNorm (U 0 0 - U 1 0) ^ 2 < Λ₀ / 3 := by
      rw [hU01_sq]; linarith
    have hlt : frobNorm (U 0 0 - U 1 0) < Real.sqrt (Λ₀ / 3) := by
      rw [← Real.sqrt_sq (frobNorm_nonneg _)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    exact hle.trans_lt hlt
  have hΛ_pos : 0 < Λ₀ := by linarith
  have hc_adm : 2 * ensembleDiam H / κ < 2 * (Λ₀ / 3) ^ ((3 : ℝ) / 2) := by
    have hM_lt : m₀ < Real.sqrt (Λ₀ / 3) := by
      rw [hm₀_eq, hΛ₀_eq]
      exact mFn_lt_sqrt_lambdaFn_div_three (by linarith) hβ_one
    have hmono := strictMonoOn_cubicDepressed hΛ_pos.le
      (Set.mem_Icc.2 ⟨by linarith, hM_lt.le⟩) (Set.mem_Icc.2 ⟨Real.sqrt_nonneg _, le_rfl⟩) hM_lt
    have hsq : Real.sqrt (Λ₀ / 3) ^ 2 = Λ₀ / 3 := Real.sq_sqrt (by positivity)
    have hcube : Real.sqrt (Λ₀ / 3) ^ 3 = (Λ₀ / 3) * Real.sqrt (Λ₀ / 3) := by
      rw [pow_succ, hsq]
    have hrpow : (Λ₀ / 3) ^ ((3 : ℝ) / 2) = (Λ₀ / 3) * Real.sqrt (Λ₀ / 3) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hmax : Λ₀ * Real.sqrt (Λ₀ / 3) - Real.sqrt (Λ₀ / 3) ^ 3 =
        2 * (Λ₀ / 3) ^ ((3 : ℝ) / 2) := by
      rw [hcube, hrpow]; ring
    have hc_eq : 2 * ensembleDiam H / κ = 2 * (ensembleDiam H / κ) := by ring
    linarith
  have hinit : (fun k ↦ U k 0) ∈
      ensembleBall (cubicAlpha2 Λ₀ (2 * ensembleDiam H / κ)) :=
    mem_ensembleBall_iff.2 (hDU₀_lt.trans (sqrt_div_three_lt_cubicAlpha2 hΛ_pos (by positivity)
      hc_adm))
  have hDH_thresh' : ensembleDiam H / κ <
      (1 / 2) * (lambdaFn (κ * h₀) * mFn (κ * h₀) - mFn (κ * h₀) ^ 3) := by
    rw [← hΛ₀_eq, ← hm₀_eq]; exact hDH_thresh
  have hinit' : (fun k ↦ U k 0) ∈
      ensembleBall (cubicAlpha2 (lambdaFn (κ * h₀)) (2 * ensembleDiam H / κ)) := by
    rw [← hΛ₀_eq]; exact hinit
  have hlock := (dlmBFlow_asymptotic_state_locking hH hκ hh₀ hβ_one hDH_thresh' hU₀ hinit').1
  have hunif :=
    (dlmBFlow_uniform_in_time_convergence hH hκ hh₀ hβ_one hDH_thresh' hsol hU₀ hinit').2.1
  exact ⟨H, κ, h₀, U, hH, hDH_pos, hκ, hh₀, hβ_one, hDH_thresh',
    hsol, hU₀, hinit', hlock, hunif⟩

end Theorem62

end Papers.arxiv_2110_12366
