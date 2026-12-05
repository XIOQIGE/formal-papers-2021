module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.BottleneckMixing
public import Papers.arxiv_2102_05279.Contraction
public import Papers.arxiv_2102_05279.SpectralPerturb
public import Papers.arxiv_2102_05279.Variance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Pre-Cutoff Statistics, Positive-Start Contraction, and Finite-$n$ Drift Lower Bounds

This module formalizes the finite-$n$ lower-bound machinery from Section 5.2 of Heejune Kim,
*Cutoff phenomenon of the Glauber dynamics for the Ising model on complete multipartite graphs in
the high temperature regime* (`arXiv:2102.05279`):

1. **Distinguishing-statistic TV bound and hyperbolic tangent inequality**:
   `tvDistVec_ge_one_sub_eight_div_sq`, `tvDistVec_ge_one_sub_eight_div_sq_of_pos`, and
   `sub_sq_div_three_le_tanh` ($\tanh x \ge x - x^2 / 3$ for all $x \in \mathbb{R}$).
2. **Positive-start $\ell^1$ expectation bound (`\thlabel{finallemma}`)**:
   `vecExpect_pow_magMatrix_magOfState_nonneg`, `vecExpect_pow_magMatrix_magOfState_le`,
   `sum_vecExpect_pow_magMatrix_magOfState_le`, and `vecExpect_pow_magMatrix_sum_abs_magOfState_le`.
3. **Equilibrium variance and finite-$n$ iterated drift lower bound (`\eqref{compute}`)**:
   `vecExpect_gibbsVec_sum_perronLeftVec_mul_eq_zero`,
   `vecVar_gibbsVec_sum_perronLeftVec_mul_le_div`,
   `vecExpect_glauberMatrix_sum_perronLeftVec_mul_ge`,
   `vecExpect_magMatrix_sum_perronLeftVec_mul_ge`, `abs_magOfState_le_partProp`,
   `sum_sq_div_partProp_le_one`, and `vecExpect_pow_magMatrix_sum_perronLeftVec_mul_ge`.

## Main declarations

- `tvDistVec_ge_one_sub_eight_div_sq`, `tvDistVec_ge_one_sub_eight_div_sq_of_pos`
- `sub_sq_div_three_le_tanh`
- `vecExpect_pow_magMatrix_magOfState_nonneg`, `vecExpect_pow_magMatrix_magOfState_le`
- `sum_vecExpect_pow_magMatrix_magOfState_le`, `vecExpect_pow_magMatrix_sum_abs_magOfState_le`
- `vecExpect_gibbsVec_sum_perronLeftVec_mul_eq_zero`
- `vecVar_gibbsVec_sum_perronLeftVec_mul_le_div`
- `vecExpect_glauberMatrix_sum_perronLeftVec_mul_ge`
- `vecExpect_magMatrix_sum_perronLeftVec_mul_ge`
- `abs_magOfState_le_partProp`, `sum_sq_div_partProp_le_one`
- `vecExpect_pow_magMatrix_sum_perronLeftVec_mul_ge`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- `\thlabel{statistics}`: `tvDistVec_ge_one_sub_eight_div_sq`,
  `tvDistVec_ge_one_sub_eight_div_sq_of_pos`.
- `\thlabel{finallemma}`: `vecExpect_pow_magMatrix_magOfState_nonneg`,
  `sum_vecExpect_pow_magMatrix_magOfState_le`, `vecExpect_pow_magMatrix_sum_abs_magOfState_le`.
- `\eqref{compute}` and Section 5.2 finite-$n$ drift step:
  `vecExpect_gibbsVec_sum_perronLeftVec_mul_eq_zero`,
  `vecVar_gibbsVec_sum_perronLeftVec_mul_le_div`,
  `vecExpect_glauberMatrix_sum_perronLeftVec_mul_ge`,
  `vecExpect_magMatrix_sum_perronLeftVec_mul_ge`,
  `vecExpect_pow_magMatrix_sum_perronLeftVec_mul_ge`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Distinguishing-statistic TV bound (`\thlabel{statistics}`) and `tanh` bound -/

section StatisticsAndTanh

/-- **Distinguishing-statistic total-variation lower bound** (`\thlabel{statistics}`):
if `0 < r`, `vecExpect ν₁ f ≠ vecExpect ν₂ f`, and
`r * √(max (vecVar ν₁ f) (vecVar ν₂ f)) ≤ |vecExpect ν₁ f - vecExpect ν₂ f|`, then
`1 - 8 / r ^ 2 ≤ tvDistVec ν₁ ν₂`. -/
theorem tvDistVec_ge_one_sub_eight_div_sq {S : Type*} [Fintype S] {ν₁ ν₂ : S → ℝ}
    (hν₁ : IsProbDist ν₁) (hν₂ : IsProbDist ν₂) (f : S → ℝ) {r : ℝ} (hr : 0 < r)
    (hne : vecExpect ν₁ f ≠ vecExpect ν₂ f)
    (hsep : r * Real.sqrt (max (vecVar ν₁ f) (vecVar ν₂ f)) ≤ |vecExpect ν₁ f - vecExpect ν₂ f|) :
    1 - 8 / r ^ 2 ≤ tvDistVec ν₁ ν₂ := by
  set v : ℝ := max (vecVar ν₁ f) (vecVar ν₂ f)
  have hv_nn : 0 ≤ v := le_max_of_le_left (vecVar_nonneg hν₁.nonneg f)
  have hsq : r ^ 2 * v ≤ (vecExpect ν₁ f - vecExpect ν₂ f) ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hr.le (Real.sqrt_nonneg v)) hsep 2
    rwa [mul_pow, Real.sq_sqrt hv_nn, sq_abs] at hpow
  have hd_pos : 0 < (vecExpect ν₁ f - vecExpect ν₂ f) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hdiv : 8 * v / (vecExpect ν₁ f - vecExpect ν₂ f) ^ 2 ≤ 8 / r ^ 2 := by
    rw [div_le_div_iff₀ hd_pos (sq_pos_of_pos hr)]
    linarith
  have hbase := tvDistVec_ge_one_sub_eight_mul_max_var_div hν₁ hν₂ hne
  linarith

/-- Corollary of `tvDistVec_ge_one_sub_eight_div_sq` deriving `vecExpect ν₁ f ≠ vecExpect ν₂ f`
from `0 < r` and `0 < max (vecVar ν₁ f) (vecVar ν₂ f)`. -/
theorem tvDistVec_ge_one_sub_eight_div_sq_of_pos {S : Type*} [Fintype S] {ν₁ ν₂ : S → ℝ}
    (hν₁ : IsProbDist ν₁) (hν₂ : IsProbDist ν₂) (f : S → ℝ) {r : ℝ} (hr : 0 < r)
    (hσ : 0 < max (vecVar ν₁ f) (vecVar ν₂ f))
    (hsep : r * Real.sqrt (max (vecVar ν₁ f) (vecVar ν₂ f)) ≤ |vecExpect ν₁ f - vecExpect ν₂ f|) :
    1 - 8 / r ^ 2 ≤ tvDistVec ν₁ ν₂ := by
  have hpos : 0 < |vecExpect ν₁ f - vecExpect ν₂ f| :=
    lt_of_lt_of_le (mul_pos hr (Real.sqrt_pos.mpr hσ)) hsep
  have hne : vecExpect ν₁ f ≠ vecExpect ν₂ f := fun h ↦ by simp [h] at hpos
  exact tvDistVec_ge_one_sub_eight_div_sq hν₁ hν₂ f hr hne hsep

private lemma monotone_sub_tanh : Monotone (fun t : ℝ ↦ t - Real.tanh t) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - Real.tanh s) (Real.tanh t ^ 2) t :=
    fun t ↦ ((hasDerivAt_id' t).sub (Real.hasDerivAt_tanh t)).congr_deriv (by
      rw [← Real.one_sub_tanh_sq t]
      ring)
  exact monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by rw [(hderiv t).deriv]; exact sq_nonneg _)

private lemma sub_cube_div_three_le_tanh_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 ≤ Real.tanh t := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.tanh u - (u - u ^ 3 / 3))
      (s ^ 2 - Real.tanh s ^ 2) s := fun s ↦ by
    have h1 := Real.hasDerivAt_tanh s
    have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3) (1 - s ^ 2) s :=
      ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv (by norm_num)
    exact (h1.sub h2).congr_deriv (by rw [← Real.one_sub_tanh_sq s]; ring)
  have hmono : MonotoneOn (fun u : ℝ ↦ Real.tanh u - (u - u ^ 3 / 3)) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hle : Real.tanh s ≤ s := by simpa using monotone_sub_tanh hs0
        have hnn : 0 ≤ Real.tanh s := Real.tanh_nonneg hs0
        nlinarith)
  simpa using hmono Set.self_mem_Ici (ht : t ∈ Set.Ici 0) ht

/-- Global quadratic lower bound `x - x ^ 2 / 3 ≤ Real.tanh x` for all `x : ℝ`. -/
theorem sub_sq_div_three_le_tanh (x : ℝ) : x - x ^ 2 / 3 ≤ Real.tanh x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have hle : x - Real.tanh x ≤ 0 := by simpa using monotone_sub_tanh hx0
    linarith [sq_nonneg x]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hcube : x ^ 3 ≤ x ^ 2 := by nlinarith
      linarith [sub_cube_div_three_le_tanh_of_nonneg hx0.le]
    · have hquad : x - x ^ 2 / 3 ≤ 3 / 4 := by linarith [sq_nonneg (2 * x - 3)]
      have htanh1 : (3 / 4 : ℝ) < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        set e : ℝ := Real.exp 1
        have he_gt : (2.7 : ℝ) < e := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he_pos : 0 < e := Real.exp_pos 1
        rw [Real.exp_neg 1]
        have hden : 0 < (e + e⁻¹) / 2 := by positivity
        rw [lt_div_iff₀ hden]
        have he2 : (7.29 : ℝ) < e ^ 2 := by nlinarith
        have hmul : (e - e⁻¹) / 2 - (3 / 4) * ((e + e⁻¹) / 2) = (e ^ 2 - 7) / (8 * e) := by
          field_simp [he_pos.ne']
          ring
        have hpos_num : 0 < (e ^ 2 - 7) / (8 * e) := div_pos (by linarith) (by positivity)
        linarith
      have htanhx : Real.tanh 1 ≤ Real.tanh x := Real.tanh_strictMono.monotone hx1.le
      linarith

end StatisticsAndTanh

/-! ### 2. Positive-start $\ell^1$ expectation bound (`\thlabel{finallemma}`) -/

section PositiveStartBound

private lemma vecExpect_pow_magMatrix_magStateFlip {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (t : ℕ) (s : MagState sizes) (i : Fin m) :
    vecExpect ((magMatrix sizes β ^ t) (magStateFlip sizes s)) (fun u ↦ magOfState sizes u i) =
      -vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) := by
  rw [vecExpect_apply, vecExpect_apply]
  let e : MagState sizes ≃ MagState sizes :=
    ⟨magStateFlip sizes, magStateFlip sizes, magStateFlip_magStateFlip sizes,
      magStateFlip_magStateFlip sizes⟩
  rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [pow_magMatrix_magStateFlip, magOfState_magStateFlip, mul_neg]

private lemma midMagState_le_of_nonneg {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes)
    {s : MagState sizes} (hs : ∀ i, 0 ≤ magOfState sizes s i) :
    let s₀ : MagState sizes := fun i ↦ ⟨(sizes i + 1) / 2, by omega⟩
    magStateFlip sizes s₀ ≤ s₀ ∧ s₀ ≤ s := by
  intro s₀
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · change (magStateFlip sizes s₀ i).1 ≤ (s₀ i).1
    rw [magStateFlip_def]
    dsimp only [s₀]
    omega
  · change (s₀ i).1 ≤ (s i).1
    have hsi := hs i
    rw [magOfState_def] at hsi
    have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
    have h2 : (sizes i : ℝ) ≤ 2 * (s i : ℝ) := by
      have := mul_nonneg hsi hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this
      linarith
    have hnat : sizes i ≤ 2 * (s i).1 := by exact_mod_cast h2
    dsimp only [s₀]
    omega

/-- Nonnegativity of expected block magnetizations from a nonnegative starting state. -/
theorem vecExpect_pow_magMatrix_magOfState_nonneg {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m)
    (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (s : MagState sizes)
    (hs : ∀ i, 0 ≤ magOfState sizes s i) (t : ℕ) (i : Fin m) :
    0 ≤ vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  let s₀ : MagState sizes := fun j ↦ ⟨(sizes j + 1) / 2, by omega⟩
  obtain ⟨hflip, hs₀s⟩ := midMagState_le_of_nonneg hn hs
  have h1 := vecExpect_pow_magMatrix_magOfState_sub_nonneg hn hβ hflip t i
  rw [vecExpect_pow_magMatrix_magStateFlip] at h1
  have h2 := vecExpect_pow_magMatrix_magOfState_sub_nonneg hn hβ hs₀s t i
  linarith

/-- Coordinatewise contraction upper bound on expected magnetizations from a nonnegative starting
state. -/
theorem vecExpect_pow_magMatrix_magOfState_le {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m)
    (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (s : MagState sizes)
    (hs : ∀ i, 0 ≤ magOfState sizes s i) (t : ℕ) (i : Fin m) :
    vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ magOfState sizes s) i := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  let s₀ : MagState sizes := fun j ↦ ⟨(sizes j + 1) / 2, by omega⟩
  obtain ⟨hflip, hs₀s⟩ := midMagState_le_of_nonneg hn hs
  have h1 := vecExpect_pow_magMatrix_magOfState_sub_le hn hβ hs₀s t i
  have h2 := vecExpect_pow_magMatrix_magOfState_sub_le hn hβ (hflip.trans hs₀s) t i
  have hadd : (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ
        (fun j ↦ magOfState sizes s j - magOfState sizes s₀ j)) i +
      (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ
        (fun j ↦ magOfState sizes s j - magOfState sizes (magStateFlip sizes s₀) j)) i =
      2 * (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ
        magOfState sizes s) i := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum,
      magOfState_magStateFlip]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [vecExpect_pow_magMatrix_magStateFlip] at h2
  linarith

/-- Sum of expected magnetizations from a nonnegative starting state (`\thlabel{finallemma}`,
signed part). -/
theorem sum_vecExpect_pow_magMatrix_magOfState_le {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m)
    (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (s : MagState sizes)
    (hs : ∀ i, 0 ≤ magOfState sizes s i) (t : ℕ) :
    ∑ i : Fin m, vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        Real.sqrt (∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  calc ∑ i : Fin m, vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)
      ≤ ∑ i : Fin m,
          (contractionMatrix (partProp sizes) (totalVertices sizes) β ^ t *ᵥ
            magOfState sizes s) i :=
        Finset.sum_le_sum fun i _ ↦ vecExpect_pow_magMatrix_magOfState_le hm hpos hβ s hs t i
    _ ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
          Real.sqrt (∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i) :=
        sum_pow_contractionMatrix_mulVec_le hn hβ hp (sum_partProp_eq_one hn) t _

private lemma vecExpect_abs_le_abs_vecExpect_add_sqrt_vecVar {Ω : Type*} [Fintype Ω]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (g : Ω → ℝ) :
    vecExpect μ (fun x ↦ |g x|) ≤ |vecExpect μ g| + Real.sqrt (vecVar μ g) := by
  set E : ℝ := vecExpect μ g
  have htri : vecExpect μ (fun x ↦ |g x|) ≤ |E| + vecExpect μ (fun x ↦ |g x - E|) := by
    rw [vecExpect_apply, vecExpect_apply]
    calc ∑ x : Ω, μ x * |g x|
        ≤ ∑ x : Ω, (μ x * |E| + μ x * |g x - E|) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have habs : |g x| ≤ |E| + |g x - E| := by
            calc |g x| = |E + (g x - E)| := by ring_nf
              _ ≤ |E| + |g x - E| := abs_add_le _ _
          nlinarith [hμ.nonneg x]
      _ = |E| + ∑ x : Ω, μ x * |g x - E| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  have hcs : vecExpect μ (fun x ↦ |g x - E|) ≤ Real.sqrt (vecVar μ g) := by
    have hrew : vecExpect μ (fun x ↦ |g x - E|) =
        ∑ x : Ω, Real.sqrt (μ x) * (Real.sqrt (μ x) * |g x - E|) := by
      rw [vecExpect_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hμ.nonneg x)]
    have hmul := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Ω)
      (fun x ↦ Real.sqrt (μ x)) (fun x ↦ Real.sqrt (μ x) * |g x - E|)
    have h1 : ∑ x : Ω, Real.sqrt (μ x) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hμ.nonneg _), hμ.sum_eq_one]
    have h2 : ∑ x : Ω, (Real.sqrt (μ x) * |g x - E|) ^ 2 = vecVar μ g := by
      rw [vecVar_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hμ.nonneg x), sq_abs]
    rw [hrew]
    simpa [h1, h2] using hmul
  linarith

/-- **Positive-start $\ell^1$ expectation bound** (`\thlabel{finallemma}`): for `0 < m`,
`0 < sizes i`, `0 ≤ β`, `0 < upsilon (partProp sizes) β`, and `0 ≤ magOfState sizes s i`,
$$\mathbb{E}_s\|\mathbf{S}_t\|_1 \le g_n^t \sqrt{\sum_{i=1}^m \frac{s_i^2}{p_i}}
  + \sqrt{\frac{4 m^2 (\max_i a_i)^2}{(\min_i a_i)^2\,\upsilon\,n}}.$$ -/
theorem vecExpect_pow_magMatrix_sum_abs_magOfState_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (s : MagState sizes)
    (hs : ∀ i, 0 ≤ magOfState sizes s i) (t : ℕ) :
    vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ ∑ i : Fin m, |magOfState sizes u i|) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
          Real.sqrt (∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i) +
        Real.sqrt (4 * (m : ℝ) ^ 2 * perronLeftMax hm (partProp sizes) ^ 2 /
          (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
            (totalVertices sizes : ℝ))) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hP := (isStochasticMatrix_magMatrix hn β).pow t
  have hμ : IsProbDist ((magMatrix sizes β ^ t) s) := ⟨hP.nonneg s, hP.row_sum s⟩
  have hlin : vecExpect ((magMatrix sizes β ^ t) s)
        (fun u ↦ ∑ i : Fin m, |magOfState sizes u i|) =
      ∑ i : Fin m, vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ |magOfState sizes u i|) := by
    simp only [vecExpect_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hterm (i : Fin m) :
      vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ |magOfState sizes u i|) ≤
        vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) +
          Real.sqrt (vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) := by
    have h0 := vecExpect_abs_le_abs_vecExpect_add_sqrt_vecVar hμ (fun u ↦ magOfState sizes u i)
    rwa [abs_of_nonneg (vecExpect_pow_magMatrix_magOfState_nonneg hm hpos hβ s hs t i)] at h0
  have hcs : ∑ i : Fin m,
        Real.sqrt (vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) ≤
      Real.sqrt ((m : ℝ) * ∑ i : Fin m,
        vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) := by
    have hmul := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ))
      (fun i ↦ Real.sqrt (vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)))
    have hsq : ∑ i : Fin m,
        Real.sqrt (vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) ^ 2 =
        ∑ i : Fin m, vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (vecVar_nonneg (hP.nonneg s) _)
    simpa [hsq] using hmul
  have hvar : (m : ℝ) * ∑ i : Fin m,
        vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) ≤
      4 * (m : ℝ) ^ 2 * perronLeftMax hm (partProp sizes) ^ 2 /
        (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
          (totalVertices sizes : ℝ)) := by
    calc (m : ℝ) * ∑ i : Fin m,
          vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)
        ≤ (m : ℝ) * (4 * (m : ℝ) * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
              (totalVertices sizes : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_vecVar_pow_magMatrix_le hm hpos hβ hυ s t)
            (Nat.cast_nonneg m)
      _ = 4 * (m : ℝ) ^ 2 * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
              (totalVertices sizes : ℝ)) := by ring
  rw [hlin]
  calc ∑ i : Fin m, vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ |magOfState sizes u i|)
      ≤ ∑ i : Fin m, (vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) +
          Real.sqrt (vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i))) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin m, vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) +
          ∑ i : Fin m,
            Real.sqrt (vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i)) :=
        Finset.sum_add_distrib
    _ ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
          Real.sqrt (∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i) +
          Real.sqrt (4 * (m : ℝ) ^ 2 * perronLeftMax hm (partProp sizes) ^ 2 /
            (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
              (totalVertices sizes : ℝ))) :=
        add_le_add (sum_vecExpect_pow_magMatrix_magOfState_le hm hpos hβ s hs t)
          (hcs.trans (Real.sqrt_le_sqrt hvar))

end PositiveStartBound

/-! ### 3. Equilibrium variance and finite-$n$ iterated drift lower bound -/

section FiniteNDrift

/-- Zero equilibrium expectation of the Perron-weighted block magnetization sum. -/
theorem vecExpect_gibbsVec_sum_perronLeftVec_mul_eq_zero {m : ℕ} (sizes : Fin m → ℕ)
    (β : ℝ) :
    vecExpect (gibbsVec sizes β)
      (fun τ ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * blockMag sizes τ i) = 0 := by
  rw [vecExpect_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpull : ∑ τ : Config sizes,
        gibbsVec sizes β τ * (perronLeftVec (partProp sizes) i * blockMag sizes τ i) =
      perronLeftVec (partProp sizes) i *
        vecExpect (gibbsVec sizes β) (fun τ ↦ blockMag sizes τ i) := by
    rw [vecExpect_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, vecExpect_gibbsVec_blockMag_eq_zero, mul_zero]

/-- **Equilibrium Gibbs variance bound** for the Perron-weighted magnetization sum:
$$\mathrm{Var}_{\mu}\!\Bigl(\sum_{i=1}^m a_i S^{(i)}(\sigma)\Bigr)
  \le \frac{4 m^2}{\upsilon n}.$$ -/
theorem vecVar_gibbsVec_sum_perronLeftVec_mul_le_div {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m)
    (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (hυ : 0 < upsilon (partProp sizes) β) :
    vecVar (gibbsVec sizes β)
        (fun τ ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * blockMag sizes τ i) ≤
      4 * (m : ℝ) ^ 2 / (upsilon (partProp sizes) β * (totalVertices sizes : ℝ)) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  set π := gibbsVec sizes β
  set P := glauberMatrix sizes β
  set a := perronLeftVec (partProp sizes)
  set f : Config sizes → ℝ := fun τ ↦ ∑ i : Fin m, a i * blockMag sizes τ i
  set g : ℝ := perronEigenvalue (partProp sizes) (totalVertices sizes) β
  set B : ℝ := 4 * (m : ℝ) ^ 2 / (upsilon (partProp sizes) β * (totalVertices sizes : ℝ))
  have hπ_prob : IsProbDist π := isProbDist_gibbsVec sizes β
  have hstat := isStationaryMeasure_glauberMatrix hn β
  have hP := isStochasticMatrix_glauberMatrix hn β
  have hstep_bound (t : ℕ) : vecVar π f ≤ B + g ^ (2 * t) := by
    have hPt := hP.pow t
    have hstat_t := hstat.pow t
    have hvar_eq : vecVar π f =
        ∑ σ : Config sizes, π σ * vecExpect ((P ^ t) σ) (fun τ ↦ f τ ^ 2) := by
      rw [vecVar_eq_vecExpect_sq_sub hπ_prob f, vecExpect_gibbsVec_sum_perronLeftVec_mul_eq_zero,
        zero_pow (by omega), sub_zero]
      have htower : vecExpect π (fun τ ↦ f τ ^ 2) =
          ∑ τ : Config sizes, (π ᵥ* P ^ t) τ * f τ ^ 2 := by
        rw [hstat_t, vecExpect_apply]
      rw [htower]
      simp_rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [vecExpect_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcoord (σ : Config sizes) :
        vecExpect ((P ^ t) σ) (fun τ ↦ f τ ^ 2) ≤ B + g ^ (2 * t) := by
      have hPσ : IsProbDist ((P ^ t) σ) := ⟨hPt.nonneg σ, hPt.row_sum σ⟩
      have hv_eq : vecVar ((P ^ t) σ) f =
          vecVar ((magMatrix sizes β ^ t) (configToMagState sizes σ))
            (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i) := by
        have := vecVar_pow_glauberMatrix_comp_configToMagState sizes β t σ
          (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i)
        simpa only [f, magOfState_configToMagState] using this
      have hv_le : vecVar ((P ^ t) σ) f ≤ B :=
        hv_eq ▸ vecVar_pow_magMatrix_sum_perronLeftVec_mul_le_div hm hpos hβ hυ _ t
      have hexp_le : |vecExpect ((P ^ t) σ) f| ≤ g ^ t := by
        set s := configToMagState sizes σ
        have he_eq : vecExpect ((P ^ t) σ) f =
            vecExpect ((magMatrix sizes β ^ t) s)
              (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i) := by
          have := vecExpect_pow_glauberMatrix_comp_configToMagState sizes β t σ
            (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i)
          simpa only [f, magOfState_configToMagState] using this
        have hlin (w : MagState sizes) :
            vecExpect ((magMatrix sizes β ^ t) w)
                (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i) =
              ∑ i : Fin m, a i *
                vecExpect ((magMatrix sizes β ^ t) w) (fun u ↦ magOfState sizes u i) := by
          simp only [vecExpect_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hflip : vecExpect ((magMatrix sizes β ^ t) (magStateFlip sizes s))
              (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i) =
            -vecExpect ((magMatrix sizes β ^ t) s)
              (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i) := by
          simp_rw [hlin, vecExpect_pow_magMatrix_magStateFlip, mul_neg, Finset.sum_neg_distrib]
        have h2 : 2 * |vecExpect ((P ^ t) σ) f| ≤
            ∑ i : Fin m, |a i * vecExpect ((magMatrix sizes β ^ t) s)
                (fun u ↦ magOfState sizes u i) -
              a i * vecExpect ((magMatrix sizes β ^ t) (magStateFlip sizes s))
                (fun u ↦ magOfState sizes u i)| := by
          rw [he_eq]
          calc 2 * |vecExpect ((magMatrix sizes β ^ t) s)
                  (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i)|
              = |vecExpect ((magMatrix sizes β ^ t) s)
                    (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i) -
                  vecExpect ((magMatrix sizes β ^ t) (magStateFlip sizes s))
                    (fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i)| := by
                rw [hflip, sub_neg_eq_add, ← two_mul, abs_mul,
                  abs_of_pos (two_pos : (0 : ℝ) < 2)]
            _ = |∑ i : Fin m, (a i * vecExpect ((magMatrix sizes β ^ t) s)
                    (fun u ↦ magOfState sizes u i) -
                  a i * vecExpect ((magMatrix sizes β ^ t) (magStateFlip sizes s))
                    (fun u ↦ magOfState sizes u i))| := by
                rw [hlin s, hlin (magStateFlip sizes s), ← Finset.sum_sub_distrib]
            _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
        have hc := sum_abs_perronLeftVec_mul_vecExpect_pow_magMatrix_sub_le
          hm hpos hβ s (magStateFlip sizes s) t
        have hrhs : ∑ i : Fin m, |a i * magOfState sizes s i -
              a i * magOfState sizes (magStateFlip sizes s) i| ≤ 2 := by
          have hterm (i : Fin m) : |a i * magOfState sizes s i -
                a i * magOfState sizes (magStateFlip sizes s) i| ≤ 2 * a i := by
            rw [magOfState_magStateFlip, show a i * magOfState sizes s i -
              a i * -magOfState sizes s i = 2 * a i * magOfState sizes s i by ring,
              abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (perronLeftVec_pos hp i).le)]
            have habs : |magOfState sizes s i| ≤ 1 := by
              rw [← configToMagState_canonConfigOfMagState sizes s, magOfState_configToMagState]
              exact (abs_blockMag_le_partProp sizes _ i).trans (partProp_le_one sizes i)
            nlinarith [perronLeftVec_pos hp i]
          calc ∑ i : Fin m, |a i * magOfState sizes s i -
                  a i * magOfState sizes (magStateFlip sizes s) i|
              ≤ ∑ i : Fin m, 2 * a i := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = 2 := by rw [← Finset.mul_sum, sum_perronLeftVec_eq_one hm hp, mul_one]
        have hg_nn : 0 ≤ g ^ t := pow_nonneg (perronEigenvalue_nonneg _ hn hβ) t
        have hle2 := h2.trans (hc.trans (mul_le_mul_of_nonneg_left hrhs hg_nn))
        linarith
      have hesq : vecExpect ((P ^ t) σ) f ^ 2 ≤ g ^ (2 * t) := by
        have hsq : |vecExpect ((P ^ t) σ) f| ^ 2 ≤ (g ^ t) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hexp_le 2
        rw [sq_abs, ← pow_mul, mul_comm t 2] at hsq
        exact hsq
      linarith [vecVar_eq_vecExpect_sq_sub hPσ f]
    rw [hvar_eq]
    calc ∑ σ : Config sizes, π σ * vecExpect ((P ^ t) σ) (fun τ ↦ f τ ^ 2)
        ≤ ∑ σ : Config sizes, π σ * (B + g ^ (2 * t)) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hcoord σ) (hπ_prob.nonneg σ)
      _ = B + g ^ (2 * t) := by rw [← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]
  have hg2_nn : 0 ≤ g ^ 2 := sq_nonneg g
  have hg2_lt : g ^ 2 < 1 := by
    have hg0 : 0 ≤ g := perronEigenvalue_nonneg _ hn hβ
    have hg1 : g < 1 := perronEigenvalue_lt_one hn hυ
    nlinarith
  have htend : Tendsto (fun t : ℕ ↦ B + g ^ (2 * t)) atTop (𝓝 B) := by
    have hpow : Tendsto (fun t : ℕ ↦ (g ^ 2) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hg2_nn hg2_lt
    have hrew : (fun t : ℕ ↦ B + g ^ (2 * t)) = fun t : ℕ ↦ B + (g ^ 2) ^ t := by
      ext t; rw [← pow_mul, mul_comm]
    rw [hrew]
    simpa using tendsto_const_nhds.add hpow
  exact ge_of_tendsto htend (Eventually.of_forall hstep_bound)

/-- **One-step Glauber drift lower bound** (`\eqref{compute}`):
$$\mathbb{E}_\sigma\Bigl[\sum_{i=1}^m a_i S^{(i)}(\sigma_1)\Bigr]
  \ge g_n \sum_{i=1}^m a_i S^{(i)}(\sigma)
    - \frac{\beta^2 \sum_i a_i p_i}{3 n}\,\|\mathbf{S}(\sigma)\|_1^2.$$ -/
theorem vecExpect_glauberMatrix_sum_perronLeftVec_mul_ge {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) (β : ℝ) (σ : Config sizes) :
    perronEigenvalue (partProp sizes) (totalVertices sizes) β *
        (∑ i : Fin m, perronLeftVec (partProp sizes) i * blockMag sizes σ i) -
      (β ^ 2 * (∑ i : Fin m, perronLeftVec (partProp sizes) i * partProp sizes i) /
        (3 * (totalVertices sizes : ℝ))) *
        (∑ j : Fin m, |blockMag sizes σ j|) ^ 2 ≤
      vecExpect (glauberMatrix sizes β σ)
        (fun τ ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * blockMag sizes τ i) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hP := isStochasticMatrix_glauberMatrix hn β
  have hμ : IsProbDist (glauberMatrix sizes β σ) := ⟨hP.nonneg σ, hP.row_sum σ⟩
  set a := perronLeftVec (partProp sizes)
  set p := partProp sizes
  set n : ℝ := (totalVertices sizes : ℝ)
  set S : Fin m → ℝ := blockMag sizes σ
  have hcoord (i : Fin m) :
      (contractionMatrix p (totalVertices sizes) β *ᵥ S) i -
        p i * β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / (3 * n) ≤
      vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i) := by
    have hdrift := vecExpect_glauberMatrix_blockMag_sub hn β σ i
    have hexp_sub :
        vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i - S i) =
          vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i) - S i := by
      change vecExpect (glauberMatrix sizes β σ)
        ((fun τ ↦ blockMag sizes τ i) - fun _ ↦ S i) = _
      rw [vecExpect_sub_right, vecExpect_const hμ]
    rw [hexp_sub] at hdrift
    have htanh := sub_sq_div_three_le_tanh (β * meanField sizes σ i)
    have hmf_sq : meanField sizes σ i ^ 2 ≤ (∑ j : Fin m, |S j|) ^ 2 := by
      have habs : |meanField sizes σ i| ≤ ∑ j : Fin m, |S j| := by
        rw [meanField_def]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun _ _ _ ↦ abs_nonneg _)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    have hmul : (contractionMatrix p (totalVertices sizes) β *ᵥ S) i =
        (1 - 1 / n) * S i + (p i / n) * (β * meanField sizes σ i) := by
      simp only [Matrix.mulVec, dotProduct, contractionMatrix_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, meanField_def, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte, S]
      ring
    have hp_div_nn : 0 ≤ p i / n := div_nonneg (hp i).le hn_pos.le
    have hlin : (1 - 1 / n) * S i + (p i / n) * Real.tanh (β * meanField sizes σ i) =
        vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i) := by
      dsimp only [S, n, p] at hdrift ⊢
      rw [eq_add_of_sub_eq hdrift]
      ring
    have hstep1 : (1 - 1 / n) * S i +
        (p i / n) * (β * meanField sizes σ i - (β * meanField sizes σ i) ^ 2 / 3) ≤
        vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i) := by
      rw [← hlin]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htanh hp_div_nn)
    have hstep2 : (contractionMatrix p (totalVertices sizes) β *ᵥ S) i -
        p i * β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / (3 * n) ≤
        (1 - 1 / n) * S i +
          (p i / n) * (β * meanField sizes σ i - (β * meanField sizes σ i) ^ 2 / 3) := by
      rw [hmul]
      have hmul_sq : (p i / n) * (β ^ 2 * meanField sizes σ i ^ 2 / 3) ≤
          (p i / n) * (β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / 3) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmf_sq (sq_nonneg β))
            (by norm_num))
          hp_div_nn
      have hid1 : (p i / n) * (β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / 3) =
          p i * β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / (3 * n) := by ring
      have hid2 : (β * meanField sizes σ i) ^ 2 / 3 = β ^ 2 * meanField sizes σ i ^ 2 / 3 := by
        ring
      linarith
    exact hstep2.trans hstep1
  have hsum_expect : vecExpect (glauberMatrix sizes β σ)
        (fun τ ↦ ∑ i : Fin m, a i * blockMag sizes τ i) =
      ∑ i : Fin m, a i * vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i) := by
    simp only [vecExpect_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have heig : ∑ i : Fin m, a i * (contractionMatrix p (totalVertices sizes) β *ᵥ S) i =
      perronEigenvalue p (totalVertices sizes) β * ∑ i : Fin m, a i * S i := by
    change a ⬝ᵥ (contractionMatrix p (totalVertices sizes) β *ᵥ S) = _
    rw [Matrix.dotProduct_mulVec,
      perronLeftVec_vecMul_contractionMatrix hm hp (totalVertices sizes) β,
      smul_dotProduct, smul_eq_mul]
    rfl
  rw [hsum_expect]
  calc perronEigenvalue p (totalVertices sizes) β * ∑ i : Fin m, a i * S i -
        (β ^ 2 * (∑ i : Fin m, a i * p i) / (3 * n)) * (∑ j : Fin m, |S j|) ^ 2
      = ∑ i : Fin m, a i * ((contractionMatrix p (totalVertices sizes) β *ᵥ S) i -
          p i * β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / (3 * n)) := by
        rw [← heig]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have hsub : (β ^ 2 * (∑ i : Fin m, a i * p i) / (3 * n)) * (∑ j : Fin m, |S j|) ^ 2 =
            ∑ i : Fin m, a i * (p i * β ^ 2 * (∑ j : Fin m, |S j|) ^ 2 / (3 * n)) := by
          rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsub]
    _ ≤ ∑ i : Fin m, a i * vecExpect (glauberMatrix sizes β σ) (fun τ ↦ blockMag sizes τ i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (perronLeftVec_pos hp i).le

/-- One-step magnetization-chain drift lower bound corresponding to
`vecExpect_glauberMatrix_sum_perronLeftVec_mul_ge`. -/
theorem vecExpect_magMatrix_sum_perronLeftVec_mul_ge {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) (β : ℝ) (s : MagState sizes) :
    perronEigenvalue (partProp sizes) (totalVertices sizes) β *
        (∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes s i) -
      (β ^ 2 * (∑ i : Fin m, perronLeftVec (partProp sizes) i * partProp sizes i) /
        (3 * (totalVertices sizes : ℝ))) *
        (∑ j : Fin m, |magOfState sizes s j|) ^ 2 ≤
      vecExpect (magMatrix sizes β s)
        (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i) := by
  have h := vecExpect_glauberMatrix_sum_perronLeftVec_mul_ge hm hpos β
    (canonConfigOfMagState sizes s)
  have hbm (i : Fin m) :
      blockMag sizes (canonConfigOfMagState sizes s) i = magOfState sizes s i := by
    rw [← magOfState_configToMagState, configToMagState_canonConfigOfMagState]
  have he := vecExpect_pow_glauberMatrix_comp_configToMagState sizes β 1
    (canonConfigOfMagState sizes s)
    (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i)
  rw [pow_one, pow_one, configToMagState_canonConfigOfMagState] at he
  simp_rw [hbm] at h
  simpa only [magOfState_configToMagState, ← he] using h

/-- Coordinatewise bound `|magOfState sizes s i| ≤ partProp sizes i`. -/
theorem abs_magOfState_le_partProp {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) :
    |magOfState sizes s i| ≤ partProp sizes i := by
  rw [← configToMagState_canonConfigOfMagState sizes s, magOfState_configToMagState]
  exact abs_blockMag_le_partProp sizes _ i

/-- Weighted $L^2$ bound `∑ i, magOfState sizes s i ^ 2 / partProp sizes i ≤ 1` for positive
block sizes. -/
theorem sum_sq_div_partProp_le_one {m : ℕ} {sizes : Fin m → ℕ} (hm : 0 < m)
    (hpos : ∀ i, 0 < sizes i) (s : MagState sizes) :
    ∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i ≤ 1 := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  calc ∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i
      ≤ ∑ i : Fin m, partProp sizes i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpi : 0 < partProp sizes i := partProp_pos (hpos i)
        have hsq : magOfState sizes s i ^ 2 ≤ partProp sizes i ^ 2 := by
          rw [← sq_abs (magOfState sizes s i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_magOfState_le_partProp sizes s i) 2
        rw [div_le_iff₀ hpi, ← sq]
        exact hsq
    _ = 1 := sum_partProp_eq_one hn

/-- **Finite-$n$ iterated drift lower bound** on $\mathbb{E}_s[\sum_i a_i S^{(i)}_T]$ for any
nonnegative starting state `s`, step `T : ℕ`, and `0 < perronEigenvalue (partProp sizes) n β`. -/
theorem vecExpect_pow_magMatrix_sum_perronLeftVec_mul_ge {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β)
    (hg_pos : 0 < perronEigenvalue (partProp sizes) (totalVertices sizes) β)
    (s : MagState sizes) (hs : ∀ i, 0 ≤ magOfState sizes s i) (T : ℕ) :
    let V : ℝ := 4 * (m : ℝ) ^ 2 * perronLeftMax hm (partProp sizes) ^ 2 /
      (perronLeftMin hm (partProp sizes) ^ 2 * upsilon (partProp sizes) β *
        (totalVertices sizes : ℝ))
    let α : ℝ := ∑ i : Fin m, perronLeftVec (partProp sizes) i * partProp sizes i
    let Q : ℝ := ∑ i : Fin m, magOfState sizes s i ^ 2 / partProp sizes i
    perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ T *
        (∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes s i -
          (β ^ 2 * α * Q /
              (3 * upsilon (partProp sizes) β *
                perronEigenvalue (partProp sizes) (totalVertices sizes) β) +
            2 * β ^ 2 * α * (T : ℝ) * Real.sqrt V /
              (3 * (totalVertices sizes : ℝ) *
                perronEigenvalue (partProp sizes) (totalVertices sizes) β) +
            2 * β ^ 2 * α * V /
              (3 * upsilon (partProp sizes) β *
                perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ T))) ≤
      vecExpect ((magMatrix sizes β ^ T) s)
        (fun u ↦ ∑ i : Fin m, perronLeftVec (partProp sizes) i * magOfState sizes u i) := by
  intro V α Q
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hP := isStochasticMatrix_magMatrix hn β
  set p := partProp sizes
  set a := perronLeftVec p
  set g := perronEigenvalue p (totalVertices sizes) β
  set υ := upsilon p β
  set n : ℝ := (totalVertices sizes : ℝ)
  have hg_lt : g < 1 := perronEigenvalue_lt_one hn hυ
  have h1g : 1 - g = υ / n := by
    dsimp only [g, υ, n]
    rw [perronEigenvalue_eq_one_sub_upsilon_div]
    ring
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le
  have hQ_le : Q ≤ 1 := sum_sq_div_partProp_le_one hm hpos s
  have hV_nn : 0 ≤ V := by
    dsimp only [V]
    have := perronLeftMin_pos hm hp
    positivity
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronLeftVec_pos hp i).le (hp i).le
  let f : MagState sizes → ℝ := fun u ↦ ∑ i : Fin m, a i * magOfState sizes u i
  let Z : ℕ → ℝ := fun t ↦ vecExpect ((magMatrix sizes β ^ t) s) f / g ^ t
  have hstep (t : ℕ) :
      -(β ^ 2 * α / (3 * n * g)) * g ^ t * Q -
        2 * β ^ 2 * α * Real.sqrt V / (3 * n * g) -
        (2 * β ^ 2 * α * V / (3 * n * g)) * (g ^ t)⁻¹ ≤ Z (t + 1) - Z t := by
    have hPt := hP.pow t
    have hμt : IsProbDist ((magMatrix sizes β ^ t) s) := ⟨hPt.nonneg s, hPt.row_sum s⟩
    have htower : vecExpect ((magMatrix sizes β ^ (t + 1)) s) f =
        vecExpect ((magMatrix sizes β ^ t) s) (fun u ↦ vecExpect (magMatrix sizes β u) f) := by
      simp only [vecExpect_apply, pow_succ, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdrift : g * vecExpect ((magMatrix sizes β ^ t) s) f -
          (β ^ 2 * α / (3 * n)) * vecExpect ((magMatrix sizes β ^ t) s)
            (fun u ↦ (∑ j : Fin m, |magOfState sizes u j|) ^ 2) ≤
        vecExpect ((magMatrix sizes β ^ (t + 1)) s) f := by
      rw [htower, vecExpect_apply, vecExpect_apply, vecExpect_apply, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hu := vecExpect_magMatrix_sum_perronLeftVec_mul_ge hm hpos β u
      have hmul := mul_le_mul_of_nonneg_left hu (hPt.nonneg s u)
      linarith
    have hnorm2 : vecExpect ((magMatrix sizes β ^ t) s)
          (fun u ↦ (∑ j : Fin m, |magOfState sizes u j|) ^ 2) ≤
        g ^ (2 * t) * Q + 2 * g ^ t * Real.sqrt V + 2 * V := by
      have hm1 := vecExpect_pow_magMatrix_sum_abs_magOfState_le hm hpos hβ hυ s hs t
      have hm1_nn : 0 ≤ vecExpect ((magMatrix sizes β ^ t) s)
          (fun u ↦ ∑ j : Fin m, |magOfState sizes u j|) := by
        rw [vecExpect_apply]
        exact Finset.sum_nonneg fun u _ ↦
          mul_nonneg (hPt.nonneg s u) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hm1_sq : vecExpect ((magMatrix sizes β ^ t) s)
            (fun u ↦ ∑ j : Fin m, |magOfState sizes u j|) ^ 2 ≤
          (g ^ t * Real.sqrt Q + Real.sqrt V) ^ 2 :=
        pow_le_pow_left₀ hm1_nn hm1 2
      have hvar_le : vecVar ((magMatrix sizes β ^ t) s)
            (fun u ↦ ∑ j : Fin m, |magOfState sizes u j|) ≤ V := by
        calc vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ ∑ j : Fin m, |magOfState sizes u j|)
            ≤ (m : ℝ) * ∑ i : Fin m,
                vecVar ((magMatrix sizes β ^ t) s) (fun u ↦ magOfState sizes u i) :=
              vecVar_pow_magMatrix_sum_abs_le hn β s t
          _ ≤ (m : ℝ) * (4 * (m : ℝ) * perronLeftMax hm p ^ 2 /
                (perronLeftMin hm p ^ 2 * υ * n)) :=
              mul_le_mul_of_nonneg_left (sum_vecVar_pow_magMatrix_le hm hpos hβ hυ s t)
                (Nat.cast_nonneg m)
          _ = V := by dsimp only [V, p, υ, n]; ring
      have hsq_sqrt : (g ^ t * Real.sqrt Q + Real.sqrt V) ^ 2 =
          g ^ (2 * t) * Q + 2 * g ^ t * Real.sqrt Q * Real.sqrt V + V := by
        rw [add_sq, mul_pow, Real.sq_sqrt hQ_nn, Real.sq_sqrt hV_nn, ← pow_mul, mul_comm t 2]
        ring
      have hsqrtQ_le : Real.sqrt Q ≤ 1 := by simpa using Real.sqrt_le_sqrt hQ_le
      have hcross : 2 * g ^ t * Real.sqrt Q * Real.sqrt V ≤ 2 * g ^ t * Real.sqrt V := by
        have hgt_nn : 0 ≤ g ^ t := pow_nonneg hg_pos.le t
        calc 2 * g ^ t * Real.sqrt Q * Real.sqrt V
            ≤ 2 * g ^ t * 1 * Real.sqrt V := by gcongr
          _ = 2 * g ^ t * Real.sqrt V := by ring
      have hexp2 := vecVar_eq_vecExpect_sq_sub hμt (fun u ↦ ∑ j : Fin m, |magOfState sizes u j|)
      linarith
    have hgt1_pos : 0 < g ^ (t + 1) := pow_pos hg_pos (t + 1)
    have hdiv := div_le_div_of_nonneg_right hdrift hgt1_pos.le
    rw [sub_div] at hdiv
    have hZ_diff : Z (t + 1) - Z t =
        vecExpect ((magMatrix sizes β ^ (t + 1)) s) f / g ^ (t + 1) -
          g * vecExpect ((magMatrix sizes β ^ t) s) f / g ^ (t + 1) := by
      dsimp only [Z]
      rw [pow_succ g t]
      field_simp [hg_pos.ne']
    have hcoef_nn : 0 ≤ β ^ 2 * α / (3 * n) := by positivity
    have hnorm2_mul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm2 hcoef_nn) hgt1_pos.le
    have hsplit : (β ^ 2 * α / (3 * n)) * (g ^ (2 * t) * Q + 2 * g ^ t * Real.sqrt V + 2 * V) /
          g ^ (t + 1) =
        (β ^ 2 * α / (3 * n * g)) * g ^ t * Q +
          2 * β ^ 2 * α * Real.sqrt V / (3 * n * g) +
          (2 * β ^ 2 * α * V / (3 * n * g)) * (g ^ t)⁻¹ := by
      have hgt : g ^ t ≠ 0 := (pow_pos hg_pos t).ne'
      have hg2t : g ^ (2 * t) = g ^ t * g ^ t := by rw [two_mul, pow_add]
      rw [hg2t, pow_succ g t]
      field_simp [hg_pos.ne', hn_pos.ne', hgt]
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  rw [Finset.sum_range_sub Z T] at hsum
  have hZ0 : Z 0 = ∑ i : Fin m, a i * magOfState sizes s i := by
    dsimp only [Z, f]
    rw [pow_zero g, div_one, pow_zero, vecExpect_apply]
    simp [Matrix.one_apply]
  have hgeom1 : ∑ t ∈ Finset.range T, g ^ t ≤ n / υ := by
    rw [geom_sum_eq hg_lt.ne]
    have hrewrite : (g ^ T - 1) / (g - 1) = (1 - g ^ T) / (1 - g) := by
      have hne1 : g - 1 ≠ 0 := sub_ne_zero.mpr hg_lt.ne
      have hne2 : 1 - g ≠ 0 := sub_ne_zero.mpr hg_lt.ne'
      field_simp [hne1, hne2]
      ring
    rw [hrewrite, h1g, div_div_eq_mul_div, mul_comm]
    refine div_le_div_of_nonneg_right ?_ hυ.le
    have : 0 ≤ g ^ T := pow_nonneg hg_pos.le T
    nlinarith
  have hgeom2 : ∑ t ∈ Finset.range T, (g ^ t)⁻¹ ≤ (n * g / υ) * (g ^ T)⁻¹ := by
    have hr_gt : 1 < g⁻¹ := (one_lt_inv₀ hg_pos).mpr hg_lt
    have hr_sub : g⁻¹ - 1 = υ / (n * g) := by
      have h1 : 1 - g = υ / n := h1g
      field_simp [hg_pos.ne', hn_pos.ne'] at h1 ⊢
      linarith
    have hpow_inv (t : ℕ) : (g ^ t)⁻¹ = (g⁻¹) ^ t := (inv_pow g t).symm
    simp_rw [hpow_inv, geom_sum_eq hr_gt.ne', hr_sub]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hυ.le
    have : 0 ≤ n * g := mul_nonneg hn_pos.le hg_pos.le
    linarith
  have hsum1 : ∑ t ∈ Finset.range T, (β ^ 2 * α / (3 * n * g)) * g ^ t * Q ≤
      β ^ 2 * α * Q / (3 * υ * g) := by
    have hpull : ∑ t ∈ Finset.range T, (β ^ 2 * α / (3 * n * g)) * g ^ t * Q =
        (β ^ 2 * α * Q / (3 * n * g)) * ∑ t ∈ Finset.range T, g ^ t := by
      rw [Finset.mul_sum (Finset.range T) (fun t ↦ g ^ t) (β ^ 2 * α * Q / (3 * n * g))]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]
    calc (β ^ 2 * α * Q / (3 * n * g)) * ∑ t ∈ Finset.range T, g ^ t
        ≤ (β ^ 2 * α * Q / (3 * n * g)) * (n / υ) :=
          mul_le_mul_of_nonneg_left hgeom1 (by positivity)
      _ = β ^ 2 * α * Q / (3 * υ * g) := by
          field_simp [hn_pos.ne', hg_pos.ne', hυ.ne']
  have hsum2 : ∑ _t ∈ Finset.range T, 2 * β ^ 2 * α * Real.sqrt V / (3 * n * g) =
      2 * β ^ 2 * α * (T : ℝ) * Real.sqrt V / (3 * n * g) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum3 : ∑ t ∈ Finset.range T, (2 * β ^ 2 * α * V / (3 * n * g)) * (g ^ t)⁻¹ ≤
      2 * β ^ 2 * α * V / (3 * υ * g ^ T) := by
    rw [← Finset.mul_sum (Finset.range T) (fun t ↦ (g ^ t)⁻¹) (2 * β ^ 2 * α * V / (3 * n * g))]
    calc (2 * β ^ 2 * α * V / (3 * n * g)) * ∑ t ∈ Finset.range T, (g ^ t)⁻¹
        ≤ (2 * β ^ 2 * α * V / (3 * n * g)) * ((n * g / υ) * (g ^ T)⁻¹) :=
          mul_le_mul_of_nonneg_left hgeom2 (by positivity)
      _ = 2 * β ^ 2 * α * V / (3 * υ * g ^ T) := by
          have hgT : g ^ T ≠ 0 := (pow_pos hg_pos T).ne'
          field_simp [hn_pos.ne', hg_pos.ne', hυ.ne', hgT]
  have hneg_sum : -(β ^ 2 * α * Q / (3 * υ * g) +
        2 * β ^ 2 * α * (T : ℝ) * Real.sqrt V / (3 * n * g) +
        2 * β ^ 2 * α * V / (3 * υ * g ^ T)) ≤
      ∑ t ∈ Finset.range T, (-(β ^ 2 * α / (3 * n * g)) * g ^ t * Q -
        2 * β ^ 2 * α * Real.sqrt V / (3 * n * g) -
        (2 * β ^ 2 * α * V / (3 * n * g)) * (g ^ t)⁻¹) := by
    simp_rw [sub_eq_add_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith
  have hgT_pos : 0 < g ^ T := pow_pos hg_pos T
  have hmain : Z 0 - (β ^ 2 * α * Q / (3 * υ * g) +
      2 * β ^ 2 * α * (T : ℝ) * Real.sqrt V / (3 * n * g) +
      2 * β ^ 2 * α * V / (3 * υ * g ^ T)) ≤ Z T := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmain hgT_pos.le
  rw [hZ0] at hmul
  simpa only [Z, mul_div_cancel₀ _ hgT_pos.ne'] using hmul

end FiniteNDrift

end Papers.arxiv_2102_05279
