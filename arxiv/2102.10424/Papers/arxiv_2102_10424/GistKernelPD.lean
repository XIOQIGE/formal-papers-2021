module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.KernelSpectrum
public import Papers.arxiv_2102_10424.ProbConcentration

/-!
# Finite-Width GIST-K Perturbation and Positive Definiteness (Lemma 1)

This module proves the symmetry, Hermiticity, measurability of `KernelGoodEvent`, deterministic
operator-norm and minimum-eigenvalue perturbation bounds for the finite-width subnetwork kernels
`hSub` and `gistKSub`, the union-bound threshold lemma for `KernelGoodEvent`, and the repaired
Lemma 1 (`\label{PD_GISTK}`) establishing uniform positive definiteness and minimum-eigenvalue
lower bounds `\lambda_{\min}(\mathbf{G}^{(j)}(t, t', k)) \ge \lambda_0 / 2` with high
probability over `gistMeasure`.

## Main declarations

- **Symmetry, Hermiticity, and measurability**:
  `isSymm_hSub`, `isHermitian_hSub`, `isHermitian_gistKSub`, `measurableSet_kernelGoodEvent`.
- **Deterministic kernel perturbation on `KernelGoodEvent`**:
  `abs_hSub_sub_hSub_le_of_ball`, `l2_opNorm_hSub_sub_hInf_le_of_kernelGoodEvent`,
  `l2_opNorm_gistKSub_sub_gistKInf_le_of_kernelGoodEvent`,
  `minEigenvalue_gistKSub_ge_of_kernelGoodEvent`,
  `minEigenvalue_gistKSub_ge_half_of_kernelGoodEvent`, `posDef_gistKSub_of_kernelGoodEvent`.
- **Probability threshold and repaired Lemma 1 (`\label{PD_GISTK}`)**:
  `gistMeasure_kernelGoodEvent_compl_le_of_thresholds`, `pd_gistk_kernelGoodEvent`, `pd_gistk`,
  `pd_gistk_kernelGoodEvent_of_nontrivial`, `pd_gistk_of_nontrivial`.

## Source correspondence

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14):
- Appendix C.4 & C.6, Lemma 1 (`example_paper.tex:1223-1229, 1423-1437`):
  kernel perturbation around initialization, Weyl minimum-eigenvalue bound, probability union
  bound, and positive definiteness of all subnetwork `GIST-K` matrices on a trajectory ball.

## Formalization Notes

- In Lemma 1 (`example_paper.tex:1225, 1436`), the overparameterization
  condition is misstated with `\lambda_0^{-1}` instead of `\lambda_0^{-2}`. The Hoeffding
  concentration bound `2 n^2 \exp(-d_1 \lambda_0^2 / (128 n^2))` requires
  `d_1 = \Omega(\lambda_0^{-2} n^2 \log(T m n / \delta))`, and the Chernoff subnetwork flip
  exponent `d_1 \lambda_0 / (480 m n)` likewise yields `\lambda_0^{-2}` once combined with
  `\lambda_0 \le 2 / m` (`minEigenvalue_gistKInf_le_two_div_m`). Here `pd_gistk` formalizes the
  repaired quadratic `\lambda_0^{-2}` width threshold
  `960 n^2 \lambda_0^{-2} \log(6 T m n^2 / \delta) \le d_1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10424

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Symmetry, Hermiticity, and Measurability of `KernelGoodEvent` -/

section SymmetryAndMeasurability

/-- Symmetry (`IsSymm`) of the finite-width subnetwork Gram matrix `hSub`. -/
theorem isSymm_hSub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    (hSub G X m_t j θ).IsSymm := by
  ext i i'
  simp only [Matrix.transpose_apply, hSub_apply]
  rw [real_inner_comm (transformedFeature G X i') (transformedFeature G X i)]
  simp_rw [and_comm (a := 0 ≤ ⟪transformedFeature G X i', _⟫_ℝ)]

/-- Real symmetry (`IsHermitian`) of the finite-width subnetwork Gram matrix `hSub`. -/
theorem isHermitian_hSub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    (hSub G X m_t j θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hSub G X m_t j θ)

/-- Real symmetry (`IsHermitian`) of the finite-width `GIST-K` matrix `gistKSub`. -/
theorem isHermitian_gistKSub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    (gistKSub G X m_t j θ).IsHermitian := by
  rw [Matrix.IsHermitian, gistKSub_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_aggMatrix G).eq, (isHermitian_hSub G X m_t j θ).eq, Matrix.mul_assoc]

private lemma measurable_theta_coord (d d₁ m T : ℕ) (r : Fin d₁) :
    Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ ω.1 r) :=
  (measurable_pi_apply r).comp measurable_fst

private lemma measurable_mask_coord (d d₁ m T : ℕ) (t : Fin T) (r : Fin d₁) :
    Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ ω.2.2 t r) :=
  (measurable_pi_apply r).comp ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))

private lemma measurable_maskEntry_eval (d d₁ m T : ℕ) (t : Fin T) (j : Fin m) (r : Fin d₁) :
    Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ maskEntry (ω.2.2 t) j r) := by
  have hf : Measurable (fun z : Fin m ↦ if z = j then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  have hfun : (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
      ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ maskEntry (ω.2.2 t) j r) =
      fun ω ↦ (fun z : Fin m ↦ if z = j then (1 : ℝ) else 0) (ω.2.2 t r) := by
    funext ω
    exact maskEntry_def (ω.2.2 t) j r
  rw [hfun]
  exact hf.comp (measurable_mask_coord d d₁ m T t r)

private lemma measurable_inner_nonneg_pair' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (x y : E) :
    Measurable (fun θ : E ↦ if 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ then (1 : ℝ) else 0) := by
  have hset : MeasurableSet {θ : E | 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ} :=
    (isClosed_le continuous_const (innerSL ℝ x).continuous).measurableSet.inter
      (isClosed_le continuous_const (innerSL ℝ y).continuous).measurableSet
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_inner_slab_ind {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) (rTraj : ℝ) :
    Measurable (fun θ : E ↦ if |⟪x, θ⟫_ℝ| ≤ rTraj * ‖x‖ then (1 : ℝ) else 0) := by
  have hset : MeasurableSet {θ : E | |⟪x, θ⟫_ℝ| ≤ rTraj * ‖x‖} :=
    (isClosed_le (innerSL ℝ x).continuous.abs continuous_const).measurableSet
  exact Measurable.ite hset measurable_const measurable_const

/-- `KernelGoodEvent G X s₀ rTraj` defines a measurable subset of the joint `gistMeasure`
sample space. -/
theorem measurableSet_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (s₀ rTraj : ℝ) :
    MeasurableSet
      {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
        KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2} := by
  simp_rw [kernelGoodEvent_iff]
  have h1 : MeasurableSet
      {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
        ∀ t : Fin T, ∀ j : Fin m, ∀ u v : V,
          |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v| ≤ s₀} := by
    have heq :
        {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          ∀ t : Fin T, ∀ j : Fin m, ∀ u v : V,
            |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v| ≤ s₀} =
        ⋂ t : Fin T, ⋂ j : Fin m, ⋂ u : V, ⋂ v : V,
          {ω | |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v| ≤ s₀} := by
      ext ω
      simp
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    have hm_sub : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦
        |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v|) := by
      simp_rw [hSub_apply]
      refine continuous_abs.measurable.comp ((measurable_const.mul
        (Finset.measurable_sum _ fun r _ ↦
          (measurable_maskEntry_eval d d₁ m T t j r).mul
            ((measurable_inner_nonneg_pair' (transformedFeature G X u)
              (transformedFeature G X v)).comp
              (measurable_theta_coord d d₁ m T r)))).sub measurable_const)
    exact measurableSet_le hm_sub measurable_const
  have h2 : MeasurableSet
      {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
        ∀ u : V,
          (∑ r : Fin d₁,
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
              rTraj * ‖transformedFeature G X u‖
            then (1 : ℝ) else 0) ≤ 4 * (d₁ : ℝ) * rTraj} := by
    have heq :
        {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          ∀ u : V,
            (∑ r : Fin d₁,
              if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
                rTraj * ‖transformedFeature G X u‖
              then (1 : ℝ) else 0) ≤ 4 * (d₁ : ℝ) * rTraj} =
        ⋂ u : V,
          {ω | (∑ r : Fin d₁,
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
              rTraj * ‖transformedFeature G X u‖
            then (1 : ℝ) else 0) ≤ 4 * (d₁ : ℝ) * rTraj} := by
      ext ω
      simp
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ ?_
    have hm_sum : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦
        ∑ r : Fin d₁,
          if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
          then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ fun r _ ↦
        (measurable_inner_slab_ind (transformedFeature G X u) rTraj).comp
          (measurable_theta_coord d d₁ m T r)
    exact measurableSet_le hm_sum measurable_const
  have h3 : MeasurableSet
      {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
        ∀ t : Fin T, ∀ j : Fin m, ∀ u : V,
          (∑ r : Fin d₁,
            maskEntry (ω.2.2 t) j r *
              if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
                rTraj * ‖transformedFeature G X u‖
              then (1 : ℝ) else 0) ≤
            3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))} := by
    have heq :
        {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          ∀ t : Fin T, ∀ j : Fin m, ∀ u : V,
            (∑ r : Fin d₁,
              maskEntry (ω.2.2 t) j r *
                if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
                  rTraj * ‖transformedFeature G X u‖
                then (1 : ℝ) else 0) ≤
              3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))} =
        ⋂ t : Fin T, ⋂ j : Fin m, ⋂ u : V,
          {ω | (∑ r : Fin d₁,
            maskEntry (ω.2.2 t) j r *
              if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
                rTraj * ‖transformedFeature G X u‖
              then (1 : ℝ) else 0) ≤
            3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))} := by
      ext ω
      simp
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun u ↦ ?_
    have hm_sum : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦
        ∑ r : Fin d₁,
          maskEntry (ω.2.2 t) j r *
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
            then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ fun r _ ↦
        (measurable_maskEntry_eval d d₁ m T t j r).mul
          ((measurable_inner_slab_ind (transformedFeature G X u) rTraj).comp
            (measurable_theta_coord d d₁ m T r))
    exact measurableSet_le hm_sum measurable_const
  exact h1.inter (h2.inter h3)

end SymmetryAndMeasurability

/-! ### 2. Deterministic Kernel Perturbation on `KernelGoodEvent` -/

section KernelPerturbation

private lemma abs_inner_le_of_sign_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x θ₀ θ' : E} {rTraj : ℝ} (hball : ‖θ' - θ₀‖ ≤ rTraj)
    (hflip : ¬ (0 ≤ ⟪x, θ'⟫_ℝ ↔ 0 ≤ ⟪x, θ₀⟫_ℝ)) :
    |⟪x, θ₀⟫_ℝ| ≤ rTraj * ‖x‖ := by
  have hdiff_le : |⟪x, θ₀⟫_ℝ - ⟪x, θ'⟫_ℝ| ≤ rTraj * ‖x‖ := by
    calc
      |⟪x, θ₀⟫_ℝ - ⟪x, θ'⟫_ℝ|
        = |⟪x, θ₀ - θ'⟫_ℝ| := by rw [← inner_sub_right]
      _ ≤ ‖x‖ * ‖θ₀ - θ'‖ := abs_real_inner_le_norm _ _
      _ = ‖θ' - θ₀‖ * ‖x‖ := by rw [norm_sub_rev, mul_comm]
      _ ≤ rTraj * ‖x‖ := mul_le_mul_of_nonneg_right hball (norm_nonneg x)
  have hprod : ⟪x, θ₀⟫_ℝ * ⟪x, θ'⟫_ℝ ≤ 0 := by
    by_cases h0 : 0 ≤ ⟪x, θ₀⟫_ℝ
    · have h' : ⟪x, θ'⟫_ℝ < 0 := lt_of_not_ge fun hge ↦ hflip ⟨fun _ ↦ h0, fun _ ↦ hge⟩
      exact mul_nonpos_of_nonneg_of_nonpos h0 h'.le
    · have h' : 0 ≤ ⟪x, θ'⟫_ℝ := by_contra fun hlt ↦ hflip ⟨fun hge ↦ absurd hge hlt,
        fun hge ↦ absurd hge h0⟩
      exact mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge h0).le h'
  have habs : |⟪x, θ₀⟫_ℝ| ≤ |⟪x, θ₀⟫_ℝ - ⟪x, θ'⟫_ℝ| := by
    by_cases h0 : 0 ≤ ⟪x, θ₀⟫_ℝ
    · have h' : ⟪x, θ'⟫_ℝ < 0 := lt_of_not_ge fun hge ↦ hflip ⟨fun _ ↦ h0, fun _ ↦ hge⟩
      rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      linarith
    · have h' : 0 ≤ ⟪x, θ'⟫_ℝ := by_contra fun hlt ↦ hflip ⟨fun hge ↦ absurd hge hlt,
        fun hge ↦ absurd hge h0⟩
      have h0lt : ⟪x, θ₀⟫_ℝ < 0 := lt_of_not_ge h0
      rw [abs_of_neg h0lt, abs_of_neg (by linarith)]
      linarith
  exact habs.trans hdiff_le

/-- Entrywise finite-width kernel perturbation bound on a radius-`rTraj` ball around `θ₀`
assuming the `KernelGoodEvent` subnetwork flip-count bound. -/
theorem abs_hSub_sub_hSub_le_of_ball {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (m_t : Fin d₁ → Fin m) (j : Fin m) {rTraj : ℝ}
    {θ₀ θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    (hball : ∀ r : Fin d₁, ‖θ' r - θ₀ r‖ ≤ rTraj)
    (hflip : ∀ u : V,
      (∑ r : Fin d₁,
        maskEntry m_t j r *
          if |⟪transformedFeature G X u, θ₀ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
          then (1 : ℝ) else 0) ≤
        3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)))
    (u v : V) :
    |hSub G X m_t j θ' u v - hSub G X m_t j θ₀ u v| ≤ 3 * rTraj / (m : ℝ) := by
  let x_u := transformedFeature G X u
  let x_v := transformedFeature G X v
  let ind : (Fin d₁ → EuclideanSpace ℝ (Fin d)) → Fin d₁ → ℝ := fun θ r ↦
    if 0 ≤ ⟪x_u, θ r⟫_ℝ ∧ 0 ≤ ⟪x_v, θ r⟫_ℝ then 1 else 0
  have hterm : ∀ r : Fin d₁,
      |ind θ' r - ind θ₀ r| ≤
        (if |⟪x_u, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_u‖ then (1 : ℝ) else 0) +
        (if |⟪x_v, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_v‖ then (1 : ℝ) else 0) := fun r ↦ by
    dsimp only [ind]
    by_cases hsign : (0 ≤ ⟪x_u, θ' r⟫_ℝ ∧ 0 ≤ ⟪x_v, θ' r⟫_ℝ) ↔
        (0 ≤ ⟪x_u, θ₀ r⟫_ℝ ∧ 0 ≤ ⟪x_v, θ₀ r⟫_ℝ)
    · simp only [hsign, sub_self, abs_zero]
      positivity
    · have hflips :
          ¬ (0 ≤ ⟪x_u, θ' r⟫_ℝ ↔ 0 ≤ ⟪x_u, θ₀ r⟫_ℝ) ∨
          ¬ (0 ≤ ⟪x_v, θ' r⟫_ℝ ↔ 0 ≤ ⟪x_v, θ₀ r⟫_ℝ) := by
        by_contra hboth
        push Not at hboth
        exact hsign ⟨fun ⟨hu, hv⟩ ↦ ⟨hboth.1.mp hu, hboth.2.mp hv⟩,
          fun ⟨hu, hv⟩ ↦ ⟨hboth.1.mpr hu, hboth.2.mpr hv⟩⟩
      have hdiff1 :
          |(if 0 ≤ ⟪x_u, θ' r⟫_ℝ ∧ 0 ≤ ⟪x_v, θ' r⟫_ℝ then (1 : ℝ) else 0) -
           (if 0 ≤ ⟪x_u, θ₀ r⟫_ℝ ∧ 0 ≤ ⟪x_v, θ₀ r⟫_ℝ then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hu_nn : 0 ≤ (if |⟪x_u, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_u‖ then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hv_nn : 0 ≤ (if |⟪x_v, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_v‖ then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      rcases hflips with hu | hv
      · have hbu : |⟪x_u, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_u‖ := abs_inner_le_of_sign_ne (hball r) hu
        have h1 : (if |⟪x_u, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_u‖ then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hbu h
        linarith
      · have hbv : |⟪x_v, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_v‖ := abs_inner_le_of_sign_ne (hball r) hv
        have h1 : (if |⟪x_v, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_v‖ then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hbv h
        linarith
  have hsum_le :
      |∑ r : Fin d₁, maskEntry m_t j r * (ind θ' r - ind θ₀ r)| ≤
        3 * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by
    calc
      |∑ r : Fin d₁, maskEntry m_t j r * (ind θ' r - ind θ₀ r)|
        ≤ ∑ r : Fin d₁, |maskEntry m_t j r * (ind θ' r - ind θ₀ r)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin d₁, maskEntry m_t j r * |ind θ' r - ind θ₀ r| := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (maskEntry_nonneg m_t j r)]
      _ ≤ ∑ r : Fin d₁,
            (maskEntry m_t j r * (if |⟪x_u, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_u‖ then (1 : ℝ) else 0) +
             maskEntry m_t j r * (if |⟪x_v, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_v‖ then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hterm r) (maskEntry_nonneg m_t j r)
      _ = (∑ r : Fin d₁,
              maskEntry m_t j r * (if |⟪x_u, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_u‖ then (1 : ℝ) else 0)) +
            (∑ r : Fin d₁,
              maskEntry m_t j r * (if |⟪x_v, θ₀ r⟫_ℝ| ≤ rTraj * ‖x_v‖ then (1 : ℝ) else 0)) :=
            Finset.sum_add_distrib
      _ ≤ 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) + 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) :=
            add_le_add (hflip u) (hflip v)
      _ = 3 * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by ring
  have hinner_le : |⟪x_u, x_v⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hxhat_le u) (hxhat_le v) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hd1_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have hdiff_eq :
      hSub G X m_t j θ' u v - hSub G X m_t j θ₀ u v =
        (d₁ : ℝ)⁻¹ * ⟪x_u, x_v⟫_ℝ * ∑ r : Fin d₁, maskEntry m_t j r * (ind θ' r - ind θ₀ r) := by
    rw [hSub_apply, hSub_apply]
    simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rfl
  rw [hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d₁))]
  calc
    (d₁ : ℝ)⁻¹ * |⟪x_u, x_v⟫_ℝ| * |∑ r : Fin d₁, maskEntry m_t j r * (ind θ' r - ind θ₀ r)|
      ≤ ((d₁ : ℝ)⁻¹ * 1) * |∑ r : Fin d₁, maskEntry m_t j r * (ind θ' r - ind θ₀ r)| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr (Nat.cast_nonneg d₁)))
          (abs_nonneg _)
    _ = (d₁ : ℝ)⁻¹ * |∑ r : Fin d₁, maskEntry m_t j r * (ind θ' r - ind θ₀ r)| := by rw [mul_one]
    _ ≤ (d₁ : ℝ)⁻¹ * (3 * ((d₁ : ℝ) * rTraj / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg d₁))
    _ = ((d₁ : ℝ)⁻¹ * (d₁ : ℝ)) * (3 * rTraj / (m : ℝ)) := by ring
    _ = 3 * rTraj / (m : ℝ) := by rw [inv_mul_cancel₀ hd1_ne, one_mul]

/-- Operator-norm deviation `‖hSub(θ') - hInf‖ ≤ n * (s₀ + 3 rTraj / m)` on `KernelGoodEvent`. -/
theorem l2_opNorm_hSub_sub_hInf_le_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) (j : Fin m) {θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    (hball : ∀ r : Fin d₁, ‖θ' r - θ₀ r‖ ≤ rTraj) :
    ‖hSub G X (m_seq t) j θ' - hInf G m X‖ ≤
      (Fintype.card V : ℝ) * (s₀ + 3 * rTraj / (m : ℝ)) := by
  by_cases hV : Nonempty V
  · obtain ⟨u₀⟩ := hV
    obtain ⟨hgood1, _, hgood3⟩ := (kernelGoodEvent_iff G X s₀ rTraj θ₀ m_seq).mp hgood
    have hs₀ : 0 ≤ s₀ := (abs_nonneg _).trans (hgood1 t j u₀ u₀)
    have hrTraj : 0 ≤ rTraj := (norm_nonneg _).trans (hball ⟨0, hd₁⟩)
    have hε : 0 ≤ s₀ + 3 * rTraj / (m : ℝ) := by positivity
    refine Matrix.l2_opNorm_le_card_mul_of_entry_le hε fun u v ↦ ?_
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    have htri := abs_sub_le (hSub G X (m_seq t) j θ' u v) (hSub G X (m_seq t) j θ₀ u v)
      (hInf G m X u v)
    have h1 := abs_hSub_sub_hSub_le_of_ball G hd₁ X hxhat_le (m_seq t) j hball (hgood3 t j) u v
    have h2 := hgood1 t j u v
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [Subsingleton.elim (hSub G X (m_seq t) j θ' - hInf G m X) 0, norm_zero,
      Fintype.card_eq_zero, Nat.cast_zero, zero_mul]

/-- Operator-norm deviation `‖gistKSub(θ') - gistKInf‖ ≤ 4 n s₀ + 12 n rTraj / m` on
`KernelGoodEvent`. -/
theorem l2_opNorm_gistKSub_sub_gistKInf_le_of_kernelGoodEvent {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) (j : Fin m) {θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    (hball : ∀ r : Fin d₁, ‖θ' r - θ₀ r‖ ≤ rTraj) :
    ‖gistKSub G X (m_seq t) j θ' - gistKInf G m X‖ ≤
      4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) := by
  have hdiff :
      gistKSub G X (m_seq t) j θ' - gistKInf G m X =
        aggMatrix G * (hSub G X (m_seq t) j θ' - hInf G m X) * aggMatrix G := by
    rw [gistKSub_def, gistKInf_def, Matrix.mul_sub, Matrix.sub_mul]
  have hA := l2_opNorm_aggMatrix_le_two G
  have hH := l2_opNorm_hSub_sub_hInf_le_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j hball
  have hH_nn : 0 ≤ (Fintype.card V : ℝ) * (s₀ + 3 * rTraj / (m : ℝ)) :=
    (norm_nonneg _).trans hH
  calc
    ‖gistKSub G X (m_seq t) j θ' - gistKInf G m X‖
      = ‖aggMatrix G * (hSub G X (m_seq t) j θ' - hInf G m X) * aggMatrix G‖ := by rw [hdiff]
    _ ≤ ‖aggMatrix G * (hSub G X (m_seq t) j θ' - hInf G m X)‖ * ‖aggMatrix G‖ :=
        norm_mul_le _ _
    _ ≤ (‖aggMatrix G‖ * ‖hSub G X (m_seq t) j θ' - hInf G m X‖) * ‖aggMatrix G‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (2 * ((Fintype.card V : ℝ) * (s₀ + 3 * rTraj / (m : ℝ)))) * 2 := by
        refine mul_le_mul (mul_le_mul hA hH (norm_nonneg _) (by positivity)) hA (norm_nonneg _)
          (mul_nonneg (by positivity) hH_nn)
    _ = 4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) := by ring

/-- Weyl minimum-eigenvalue lower bound for `gistKSub` on `KernelGoodEvent`. -/
theorem minEigenvalue_gistKSub_ge_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) (j : Fin m) {θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    (hball : ∀ r : Fin d₁, ‖θ' r - θ₀ r‖ ≤ rTraj) :
    (isHermitian_gistKInf G m X).minEigenvalue -
        (4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) ≤
      (isHermitian_gistKSub G X (m_seq t) j θ').minEigenvalue := by
  have hweyl := (isHermitian_gistKSub G X (m_seq t) j θ').abs_minEigenvalue_sub_le_l2_opNorm
    (isHermitian_gistKInf G m X)
  have hnorm :=
    l2_opNorm_gistKSub_sub_gistKInf_le_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j hball
  linarith [(abs_le.mp (hweyl.trans hnorm)).1]

/-- Half-eigenvalue lower bound `\lambda_0 / 2 \le \lambda_{\min}(\mathbf{G}^{(j)})` whenever the
perturbation budget is at most `\lambda_0 / 2`. -/
theorem minEigenvalue_gistKSub_ge_half_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) (j : Fin m) {θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    (hball : ∀ r : Fin d₁, ‖θ' r - θ₀ r‖ ≤ rTraj)
    (hpert : 4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤
      (isHermitian_gistKInf G m X).minEigenvalue / 2) :
    (isHermitian_gistKInf G m X).minEigenvalue / 2 ≤
      (isHermitian_gistKSub G X (m_seq t) j θ').minEigenvalue := by
  linarith [minEigenvalue_gistKSub_ge_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j hball]

/-- Positive definiteness of `gistKSub` on `KernelGoodEvent` whenever the perturbation budget is
strictly below `\lambda_0`. -/
theorem posDef_gistKSub_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) (j : Fin m) {θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    (hball : ∀ r : Fin d₁, ‖θ' r - θ₀ r‖ ≤ rTraj)
    (hpos : 4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) <
      (isHermitian_gistKInf G m X).minEigenvalue) :
    (gistKSub G X (m_seq t) j θ').PosDef := by
  refine (isHermitian_gistKSub G X (m_seq t) j θ').posDef_iff_minEigenvalue_pos.mpr ?_
  linarith [minEigenvalue_gistKSub_ge_of_kernelGoodEvent G hd₁ X hxhat_le hgood t j hball]

end KernelPerturbation

/-! ### 3. General Failure Probability Threshold and Repaired Lemma 1 (`PD_GISTK`) -/

section PdGistk

/-- General union-bound probability threshold for `KernelGoodEvent` under `gistMeasure`. -/
theorem gistMeasure_kernelGoodEvent_compl_le_of_thresholds {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (hd₁ : 0 < d₁) (hm : 0 < m) (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    {s₀ rTraj δ : ℝ} (hs₀ : 0 ≤ s₀) (hrTraj : 0 ≤ rTraj) (hδ : 0 < δ)
    (h1 : 1 / 2 * Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) ≤
      (d₁ : ℝ) * s₀ ^ 2)
    (h2 : Real.log (3 * (Fintype.card V : ℝ) / δ) ≤ (d₁ : ℝ) * rTraj)
    (h3 : 10 * (m : ℝ) * Real.log (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) ≤
      (d₁ : ℝ) * rTraj) :
    (gistMeasure d d₁ m T).real {ω | ¬KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2} ≤ δ := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ha1 : 0 < 6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ := by positivity
  have ha2 : 0 < 3 * (Fintype.card V : ℝ) / δ := by positivity
  have ha3 : 0 < 3 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ := by positivity
  have hterm1 :
      2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * d₁ * s₀ ^ 2) ≤ δ / 3 := by
    have hexp_le : Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2) ≤
        δ / (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2) := by
      have harg : -2 * (d₁ : ℝ) * s₀ ^ 2 ≤
          -Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) := by linarith
      calc
        Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2)
          ≤ Real.exp (-Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ)) :=
              Real.exp_le_exp.mpr harg
        _ = (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log ha1]
        _ = δ / (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2) := inv_div _ _
    calc
      2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * d₁ * s₀ ^ 2)
        ≤ 2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 *
            (δ / (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ / 3 := by field_simp; ring
  have hterm2 : (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj) ≤ δ / 3 := by
    have hexp_le : Real.exp (-(d₁ : ℝ) * rTraj) ≤ δ / (3 * (Fintype.card V : ℝ)) := by
      have harg : -(d₁ : ℝ) * rTraj ≤ -Real.log (3 * (Fintype.card V : ℝ) / δ) := by linarith
      calc
        Real.exp (-(d₁ : ℝ) * rTraj)
          ≤ Real.exp (-Real.log (3 * (Fintype.card V : ℝ) / δ)) := Real.exp_le_exp.mpr harg
        _ = (3 * (Fintype.card V : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log ha2]
        _ = δ / (3 * (Fintype.card V : ℝ)) := inv_div _ _
    calc
      (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj)
        ≤ (Fintype.card V : ℝ) * (δ / (3 * (Fintype.card V : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le hn_pos.le
      _ = δ / 3 := by field_simp
  have hterm3 :
      (T : ℝ) * m * (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj / (10 * m)) ≤ δ / 3 := by
    have hexp_le :
        Real.exp (-(d₁ : ℝ) * rTraj / (10 * m)) ≤
          δ / (3 * (T : ℝ) * m * (Fintype.card V : ℝ)) := by
      have hdiv : Real.log (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) ≤
          (d₁ : ℝ) * rTraj / (10 * (m : ℝ)) :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < 10 * (m : ℝ))).mpr h3
      have harg : -(d₁ : ℝ) * rTraj / (10 * (m : ℝ)) ≤
          -Real.log (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) := by
        have : -(d₁ : ℝ) * rTraj / (10 * (m : ℝ)) = -((d₁ : ℝ) * rTraj / (10 * (m : ℝ))) := by
          ring
        linarith
      calc
        Real.exp (-(d₁ : ℝ) * rTraj / (10 * m))
          ≤ Real.exp (-Real.log (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ)) :=
              Real.exp_le_exp.mpr harg
        _ = (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log ha3]
        _ = δ / (3 * (T : ℝ) * m * (Fintype.card V : ℝ)) := inv_div _ _
    calc
      (T : ℝ) * m * (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj / (10 * m))
        ≤ (T : ℝ) * m * (Fintype.card V : ℝ) *
            (δ / (3 * (T : ℝ) * m * (Fintype.card V : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ / 3 := by field_simp
  have hconc :=
    gistMeasure_kernelGoodEvent_compl_le G (T := T) hd₁ hm X hxhat_le hxhat_ne hs₀ hrTraj
  linarith

/-- Explicit `KernelGoodEvent` formulation of repaired **Lemma 1 (`\label{PD_GISTK}`)**: under
the quadratic `\lambda_0^{-2}` width condition
`960 n^2 \lambda_0^{-2} \log(6 T m n^2 / \delta) \le d_1`, the measurable event
`E = {ω | KernelGoodEvent G X (λ₀ / (16 n)) (λ₀ / (48 n)) ω.1 ω.2.2}` has probability at
least `1 - δ`, and every subnetwork kernel `gistKSub G X (ω.2.2 t) j θ'` in the
`λ₀ / (48 n)`-ball around `ω.1` has minimum eigenvalue at least `λ₀ / 2` and is positive
definite. -/
theorem pd_gistk_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (hm : 0 < m) (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (hagg : AggMatrixNonzeroMinEig G) (hnp : TransformedNonParallel G X)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hd₁_width :
      960 * (Fintype.card V : ℝ) ^ 2 *
          (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
          Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) ≤
        (d₁ : ℝ)) :
    MeasurableSet
        {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          KernelGoodEvent G X
            ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
            ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
            ω.1 ω.2.2} ∧
      1 - δ ≤ (gistMeasure d d₁ m T).real
        {ω | KernelGoodEvent G X
          ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
          ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
          ω.1 ω.2.2} ∧
      (gistMeasure d d₁ m T).real
        {ω | KernelGoodEvent G X
          ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
          ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
          ω.1 ω.2.2}ᶜ ≤ δ ∧
      ∀ ω ∈ {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          KernelGoodEvent G X
            ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
            ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
            ω.1 ω.2.2},
        ∀ (t : Fin T) (j : Fin m) (θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)),
          (∀ r : Fin d₁, ‖θ' r - ω.1 r‖ ≤
            (isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ))) →
          (isHermitian_gistKInf G m X).minEigenvalue / 2 ≤
              (isHermitian_gistKSub G X (ω.2.2 t) j θ').minEigenvalue ∧
            (gistKSub G X (ω.2.2 t) j θ').PosDef := by
  have : NeZero m := ⟨hm.ne'⟩
  let lam0 : ℝ := (isHermitian_gistKInf G m X).minEigenvalue
  let n : ℝ := Fintype.card V
  let s₀ : ℝ := lam0 / (16 * n)
  let rTraj : ℝ := lam0 / (48 * n)
  let L : ℝ := Real.log (6 * (T : ℝ) * m * n ^ 2 / δ)
  have hlam0_pos : 0 < lam0 := minEigenvalue_gistKInf_pos G hm X hagg hnp hxhat_ne
  have hlam0_le : lam0 ≤ 2 / (m : ℝ) :=
    minEigenvalue_gistKInf_le_two_div_m G hm X hxhat_ne hxhat_le
  have hn_ge : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_ge : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hT_ge : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hn_pos : 0 < n := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have harg_ge : 6 ≤ 6 * (T : ℝ) * m * n ^ 2 / δ := by
    have hnum_ge : 6 ≤ 6 * (T : ℝ) * m * n ^ 2 := by
      have h1 : 1 ≤ (T : ℝ) * m := one_le_mul_of_one_le_of_one_le hT_ge hm_ge
      have h2 : 1 ≤ n ^ 2 := one_le_pow₀ hn_ge
      nlinarith
    exact (le_div_iff₀ hδ_pos).mpr (by nlinarith)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hd₁_real_pos : (0 : ℝ) < d₁ :=
    lt_of_lt_of_le (mul_pos (by positivity) hL_pos) hd₁_width
  have hd₁ : 0 < d₁ := Nat.cast_pos.mp hd₁_real_pos
  have hs₀_nn : 0 ≤ s₀ := by positivity
  have hrTraj_nn : 0 ≤ rTraj := by positivity
  have hm_le_inv : (m : ℝ) ≤ 2 * lam0⁻¹ := by
    have hmul : (m : ℝ) * lam0 ≤ 2 := (le_div_iff₀' hm_pos).mp hlam0_le
    calc
      (m : ℝ) = (m : ℝ) * lam0 * lam0⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hlam0_pos.ne', mul_one]
      _ ≤ 2 * lam0⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hlam0_pos.le)
  have hhalf_le_inv : 1 / 2 ≤ lam0⁻¹ := by
    have hm_inv : 1 ≤ 2 * lam0⁻¹ := hm_ge.trans hm_le_inv
    linarith
  have hthr1 : 1 / 2 * L ≤ (d₁ : ℝ) * s₀ ^ 2 := by
    have hmul : (960 * n ^ 2 * lam0⁻¹ ^ 2 * L) * s₀ ^ 2 = (15 / 4 : ℝ) * L := by
      dsimp only [s₀]
      field_simp [hn_pos.ne', hlam0_pos.ne']
      ring
    calc
      1 / 2 * L ≤ (15 / 4 : ℝ) * L := by linarith
      _ = (960 * n ^ 2 * lam0⁻¹ ^ 2 * L) * s₀ ^ 2 := hmul.symm
      _ ≤ (d₁ : ℝ) * s₀ ^ 2 := mul_le_mul_of_nonneg_right hd₁_width (sq_nonneg s₀)
  have hthr2 : Real.log (3 * n / δ) ≤ (d₁ : ℝ) * rTraj := by
    have hlog_le : Real.log (3 * n / δ) ≤ L := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ_pos.le)
      have h1 : 1 ≤ (T : ℝ) * m := one_le_mul_of_one_le_of_one_le hT_ge hm_ge
      have h2 : n ≤ n ^ 2 := by nlinarith
      nlinarith
    have hcoef : 1 ≤ 20 * n * lam0⁻¹ := by
      have hprod : 1 / 2 ≤ n * lam0⁻¹ := by
        calc
          1 / 2 = 1 * (1 / 2) := (one_mul _).symm
          _ ≤ n * lam0⁻¹ := mul_le_mul hn_ge hhalf_le_inv (by norm_num) hn_pos.le
      linarith
    have hmul : (960 * n ^ 2 * lam0⁻¹ ^ 2 * L) * rTraj = (20 * n * lam0⁻¹) * L := by
      dsimp only [rTraj]
      field_simp [hn_pos.ne', hlam0_pos.ne']
      ring
    calc
      Real.log (3 * n / δ) ≤ L := hlog_le
      _ ≤ (20 * n * lam0⁻¹) * L := le_mul_of_one_le_left hL_pos.le hcoef
      _ = (960 * n ^ 2 * lam0⁻¹ ^ 2 * L) * rTraj := hmul.symm
      _ ≤ (d₁ : ℝ) * rTraj := mul_le_mul_of_nonneg_right hd₁_width hrTraj_nn
  have hthr3 : 10 * (m : ℝ) * Real.log (3 * (T : ℝ) * m * n / δ) ≤ (d₁ : ℝ) * rTraj := by
    have hlog_le : Real.log (3 * (T : ℝ) * m * n / δ) ≤ L := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ_pos.le)
      have hTmn : 0 ≤ (T : ℝ) * m * n := by positivity
      have hn2 : n ≤ n ^ 2 := by nlinarith
      nlinarith
    have hcoef : 10 * (m : ℝ) ≤ 20 * n * lam0⁻¹ := by
      calc
        10 * (m : ℝ) ≤ 10 * (2 * lam0⁻¹) := mul_le_mul_of_nonneg_left hm_le_inv (by norm_num)
        _ = 20 * 1 * lam0⁻¹ := by ring
        _ ≤ 20 * n * lam0⁻¹ := by
            gcongr
    have hmul : (960 * n ^ 2 * lam0⁻¹ ^ 2 * L) * rTraj = (20 * n * lam0⁻¹) * L := by
      dsimp only [rTraj]
      field_simp [hn_pos.ne', hlam0_pos.ne']
      ring
    calc
      10 * (m : ℝ) * Real.log (3 * (T : ℝ) * m * n / δ)
        ≤ 10 * (m : ℝ) * L := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ (20 * n * lam0⁻¹) * L := mul_le_mul_of_nonneg_right hcoef hL_pos.le
      _ = (960 * n ^ 2 * lam0⁻¹ ^ 2 * L) * rTraj := hmul.symm
      _ ≤ (d₁ : ℝ) * rTraj := mul_le_mul_of_nonneg_right hd₁_width hrTraj_nn
  have hmeas : MeasurableSet
      {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
        KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2} :=
    measurableSet_kernelGoodEvent G X s₀ rTraj
  have hcompl : (gistMeasure d d₁ m T).real
      {ω | KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2}ᶜ ≤ δ :=
    gistMeasure_kernelGoodEvent_compl_le_of_thresholds G hd₁ hm hT X hxhat_le hxhat_ne
      hs₀_nn hrTraj_nn hδ_pos hthr1 hthr2 hthr3
  have hprob : 1 - δ ≤ (gistMeasure d d₁ m T).real
      {ω | KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2} := by
    have hcompl' := hcompl
    rw [measureReal_compl hmeas, probReal_univ] at hcompl'
    linarith
  refine ⟨hmeas, hprob, hcompl, fun ω hω t j θ' hball ↦ ?_⟩
  have hpert : 4 * n * s₀ + 12 * n * rTraj / (m : ℝ) ≤ lam0 / 2 := by
    have h1 : 4 * n * s₀ = lam0 / 4 := by
      dsimp only [s₀]
      field_simp [hn_pos.ne']
      ring
    have h2 : 12 * n * rTraj / (m : ℝ) = lam0 / (4 * (m : ℝ)) := by
      dsimp only [rTraj]
      field_simp [hn_pos.ne', hm_pos.ne']
      ring
    have hm4 : lam0 / (4 * (m : ℝ)) ≤ lam0 / 4 :=
      div_le_div_of_nonneg_left hlam0_pos.le (by norm_num) (by linarith)
    linarith
  have hmin :=
    minEigenvalue_gistKSub_ge_half_of_kernelGoodEvent G hd₁ X hxhat_le hω t j hball hpert
  have hpd := posDef_gistKSub_of_kernelGoodEvent G hd₁ X hxhat_le hω t j hball (by linarith)
  exact ⟨hmin, hpd⟩

/-- **Repaired Lemma 1 (`\label{PD_GISTK}`)**: under
`960 n^2 \lambda_0^{-2} \log(6 T m n^2 / \delta) \le d_1`, there exists a measurable event `E` of
probability at least `1 - \delta` under `gistMeasure` on which every subnetwork kernel
`gistKSub G X (ω.2.2 t) j θ'` in the `\lambda_0 / (48 n)`-ball around `ω.1` has minimum
eigenvalue at least `\lambda_0 / 2` and is positive definite. -/
theorem pd_gistk {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (hm : 0 < m) (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (hagg : AggMatrixNonzeroMinEig G) (hnp : TransformedNonParallel G X)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hd₁_width :
      960 * (Fintype.card V : ℝ) ^ 2 *
          (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
          Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) ≤
        (d₁ : ℝ)) :
    ∃ E : Set
        ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)),
      MeasurableSet E ∧
        1 - δ ≤ (gistMeasure d d₁ m T).real E ∧
        (gistMeasure d d₁ m T).real Eᶜ ≤ δ ∧
        ∀ ω ∈ E, ∀ (t : Fin T) (j : Fin m) (θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)),
          (∀ r : Fin d₁, ‖θ' r - ω.1 r‖ ≤
            (isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ))) →
          (isHermitian_gistKInf G m X).minEigenvalue / 2 ≤
              (isHermitian_gistKSub G X (ω.2.2 t) j θ').minEigenvalue ∧
            (gistKSub G X (ω.2.2 t) j θ').PosDef :=
  ⟨_, pd_gistk_kernelGoodEvent G hm hT X hagg hnp hxhat_ne hxhat_le hδ_pos hδ_le hd₁_width⟩

/-- On any graph with at least two vertices (`[Nontrivial V]`), `TransformedNonParallel G X`
automatically provides `∀ i, transformedFeature G X i ≠ 0` in `pd_gistk_kernelGoodEvent`. -/
theorem pd_gistk_kernelGoodEvent_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (hm : 0 < m) (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (hagg : AggMatrixNonzeroMinEig G) (hnp : TransformedNonParallel G X)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hd₁_width :
      960 * (Fintype.card V : ℝ) ^ 2 *
          (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
          Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) ≤
        (d₁ : ℝ)) :
    MeasurableSet
        {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          KernelGoodEvent G X
            ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
            ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
            ω.1 ω.2.2} ∧
      1 - δ ≤ (gistMeasure d d₁ m T).real
        {ω | KernelGoodEvent G X
          ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
          ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
          ω.1 ω.2.2} ∧
      (gistMeasure d d₁ m T).real
        {ω | KernelGoodEvent G X
          ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
          ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
          ω.1 ω.2.2}ᶜ ≤ δ ∧
      ∀ ω ∈ {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
          KernelGoodEvent G X
            ((isHermitian_gistKInf G m X).minEigenvalue / (16 * (Fintype.card V : ℝ)))
            ((isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ)))
            ω.1 ω.2.2},
        ∀ (t : Fin T) (j : Fin m) (θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)),
          (∀ r : Fin d₁, ‖θ' r - ω.1 r‖ ≤
            (isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ))) →
          (isHermitian_gistKInf G m X).minEigenvalue / 2 ≤
              (isHermitian_gistKSub G X (ω.2.2 t) j θ').minEigenvalue ∧
            (gistKSub G X (ω.2.2 t) j θ').PosDef :=
  pd_gistk_kernelGoodEvent G hm hT X hagg hnp
    (transformedFeature_ne_zero_of_nonParallel G hnp) hxhat_le hδ_pos hδ_le hd₁_width

/-- On any graph with at least two vertices (`[Nontrivial V]`), `TransformedNonParallel G X`
automatically provides `∀ i, transformedFeature G X i ≠ 0` in `pd_gistk`. -/
theorem pd_gistk_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (hm : 0 < m) (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (hagg : AggMatrixNonzeroMinEig G) (hnp : TransformedNonParallel G X)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hd₁_width :
      960 * (Fintype.card V : ℝ) ^ 2 *
          (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
          Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) ≤
        (d₁ : ℝ)) :
    ∃ E : Set
        ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)),
      MeasurableSet E ∧
        1 - δ ≤ (gistMeasure d d₁ m T).real E ∧
        (gistMeasure d d₁ m T).real Eᶜ ≤ δ ∧
        ∀ ω ∈ E, ∀ (t : Fin T) (j : Fin m) (θ' : Fin d₁ → EuclideanSpace ℝ (Fin d)),
          (∀ r : Fin d₁, ‖θ' r - ω.1 r‖ ≤
            (isHermitian_gistKInf G m X).minEigenvalue / (48 * (Fintype.card V : ℝ))) →
          (isHermitian_gistKInf G m X).minEigenvalue / 2 ≤
              (isHermitian_gistKSub G X (ω.2.2 t) j θ').minEigenvalue ∧
            (gistKSub G X (ω.2.2 t) j θ').PosDef :=
  pd_gistk G hm hT X hagg hnp
    (transformedFeature_ne_zero_of_nonParallel G hnp) hxhat_le hδ_pos hδ_le hd₁_width

end PdGistk

end Papers.arxiv_2102_10424

end
