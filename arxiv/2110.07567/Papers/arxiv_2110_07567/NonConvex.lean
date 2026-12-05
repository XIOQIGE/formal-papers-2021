module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yuanshao Zhu, James J. Q. Yu,
   "Resource-constrained Federated Edge Learning with Heterogeneous Data: Formulation and
   Analysis", arXiv:2110.07567, https://arxiv.org/abs/2110.07567. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2110_07567.Defs
public import Papers.arxiv_2110_07567.LBFGS
public import Papers.arxiv_2110_07567.StronglyConvex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Convex Convergence Analysis: Theorem 2 (arXiv:2110.07567)

Formalizes **Theorem 2** (`main.tex:508-520`, citing Berahas–Nocedal–Takáč 2016 at
`main.tex:863-864`): finite-horizon average expected squared gradient norm bound and its
`T → ∞` asymptotic neighborhood limit for the FIM-based stochastic L-BFGS algorithm on
smooth non-convex objectives under Assumptions 3–6 and two-sided inverse-Hessian spectral
bounds, together with end-to-end wiring to `lemma_2_repaired`.

## Main results

- `theorem_2_nonconvex` (Theorem 2 finite-horizon bound, `main.tex:508-514`)
- `theorem_2_nonconvex_asymptotic` (Theorem 2 `T → ∞` limit & `limsup`, `main.tex:515`)
- `theorem_2_fim_lbfgs_end_to_end` (end-to-end wiring with `lemma_2_repaired`)
-/

public section

namespace Papers.arxiv_2110_07567

open scoped BigOperators RealInnerProductSpace Matrix MatrixOrder NNReal Topology

/-- Expected average squared gradient norm over the first `T` iterations of a stochastic
FIM-based L-BFGS trajectory (`main.tex:514`). -/
public noncomputable def avgExpectedGradNormSq {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : PMF Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (w0 : EuclideanSpace ℝ (Fin d))
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (T : ℕ) : ℝ :=
  trajExpect μ (fun traj : Fin T → Ω ↦
    ((T : ℝ))⁻¹ * ∑ t : Fin T,
      ‖gradient f (fimLBFGSIterate w0 H gradOracle α t.1
        (fun i : Fin t.1 ↦ traj (Fin.castLE (le_of_lt t.2) i)))‖ ^ 2)

/-- **Theorem 2** (`main.tex:508-520`): Non-convex convergence rate of FIM-based stochastic
L-BFGS with constant learning rate `α ∈ (0, θ₁ / (θ₂² η Λ))`.

Under Assumptions 3–6 (`IsSmooth Λ f`, lower bound `∀ ω, fStar ≤ f ω`, bounded stochastic
gradient second moment `𝔼_S[‖g(S, ω)‖²] ≤ γ² + η ‖∇ f(ω)‖²`, unbiasedness
`𝔼_S[g(S, ω)] = ∇ f(ω)`) and adapted inverse Hessian approximations satisfying
`θ₁ I ≤ 𝐇_t ≤ θ₂ I` (`0 < θ₁ ≤ θ₂`), for every `T > 0`:
`𝔼[(1 / T) ∑_{t=0}^{T-1} ‖∇ f(ω_t)‖²] ≤ (α θ₂² γ² Λ) / θ₁ + 2 (f(ω_0) - f^*) / (α θ₁ T)`. -/
public theorem theorem_2_nonconvex {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : PMF Ω) {Λ : ℝ≥0} (hΛ : 0 < (Λ : ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_smooth : IsSmooth Λ f)
    (fStar : ℝ) (hlower : ∀ w, fStar ≤ f w)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ η : ℝ} (hη : 0 < η)
    (hvar : ∀ w, pmfExpect μ (fun s ↦ ‖gradOracle s w‖ ^ 2) ≤ γ ^ 2 + η * ‖gradient f w‖ ^ 2)
    (hunbiased : ∀ w, pmfExpectVec μ (fun s ↦ gradOracle s w) = gradient f w)
    {θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ k pref, SpectralBounds θ₁ θ₂ (H k pref))
    (hα_pos : 0 < α) (hα_lt : α < θ₁ / (θ₂ ^ 2 * η * (Λ : ℝ)))
    (w0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    avgExpectedGradNormSq μ f w0 H gradOracle α T ≤
      α * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / θ₁ + 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)) := by
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hθ₁₂
  have hdenom_pos : 0 < θ₂ ^ 2 * η * (Λ : ℝ) := by positivity
  have hα_mul : α * (θ₂ ^ 2 * η * (Λ : ℝ)) < θ₁ := (lt_div_iff₀ hdenom_pos).mp hα_lt
  -- Step 1: One-step conditional descent inequality
  have hone_step : ∀ (w : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ),
      SpectralBounds θ₁ θ₂ M →
      α * θ₁ / 2 * ‖gradient f w‖ ^ 2 ≤
        f w - pmfExpect μ (fun s ↦ f (w - α • Matrix.toEuclideanLin M (gradOracle s w))) +
          α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2 := by
    intro w M hM
    let Tlin := Matrix.toEuclideanLin M
    have hdesc : ∀ s : Ω,
        f (w - α • Tlin (gradOracle s w)) ≤
          f w - α * ⟪gradient f w, Tlin (gradOracle s w)⟫ +
            (Λ : ℝ) * α ^ 2 / 2 * ‖Tlin (gradOracle s w)‖ ^ 2 := fun s ↦ by
      have hd := descent_lemma_of_isSmooth hf_smooth w (w - α • Tlin (gradOracle s w))
      have hsub : w - α • Tlin (gradOracle s w) - w = -(α • Tlin (gradOracle s w)) := by abel
      rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hα_pos, mul_pow] at hd
      linarith
    have hexp :
        pmfExpect μ (fun s ↦ f (w - α • Tlin (gradOracle s w))) ≤
          f w - α * ⟪gradient f w, Tlin (gradient f w)⟫ +
            (Λ : ℝ) * α ^ 2 / 2 * pmfExpect μ (fun s ↦ ‖Tlin (gradOracle s w)‖ ^ 2) := by
      have hm := pmfExpect_mono μ hdesc
      rw [pmfExpect_add, pmfExpect_sub, pmfExpect_const, pmfExpect_const_mul, pmfExpect_const_mul,
        pmfExpect_inner_linear μ (gradient f w) Tlin (fun s ↦ gradOracle s w), hunbiased w] at hm
      exact hm
    have hquad_lo : θ₁ * ‖gradient f w‖ ^ 2 ≤ ⟪gradient f w, Tlin (gradient f w)⟫ :=
      (spectralBounds_quadForm hM (gradient f w)).1
    have hnorm_op :
        pmfExpect μ (fun s ↦ ‖Tlin (gradOracle s w)‖ ^ 2) ≤
          θ₂ ^ 2 * (γ ^ 2 + η * ‖gradient f w‖ ^ 2) := by
      have h1 := pmfExpect_mono μ
        (fun s ↦ spectralBounds_norm_sq_le (le_of_lt hθ₁) hM (gradOracle s w))
      rw [pmfExpect_const_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hvar w) (sq_nonneg θ₂))
    have hscaled := mul_le_mul_of_nonneg_left hnorm_op
      (show 0 ≤ (Λ : ℝ) * α ^ 2 / 2 by positivity)
    have halpha_quad :
        (Λ : ℝ) * α ^ 2 / 2 * (θ₂ ^ 2 * η * ‖gradient f w‖ ^ 2) ≤
          α * θ₁ / 2 * ‖gradient f w‖ ^ 2 := by
      have hcoef : (Λ : ℝ) * α ^ 2 / 2 * (θ₂ ^ 2 * η) ≤ α * θ₁ / 2 := by nlinarith
      have hlhs : (Λ : ℝ) * α ^ 2 / 2 * (θ₂ ^ 2 * η * ‖gradient f w‖ ^ 2) =
          ((Λ : ℝ) * α ^ 2 / 2 * (θ₂ ^ 2 * η)) * ‖gradient f w‖ ^ 2 := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    nlinarith
  -- Step 2: Take total expectation at each step k and sum over k = 0 .. T - 1
  let Ef : ℕ → ℝ := fun k ↦
    trajExpect μ (fun traj : Fin k → Ω ↦ f (fimLBFGSIterate w0 H gradOracle α k traj))
  let Eg : ℕ → ℝ := fun k ↦
    trajExpect μ (fun traj : Fin k → Ω ↦
      ‖gradient f (fimLBFGSIterate w0 H gradOracle α k traj)‖ ^ 2)
  have hstep_tot : ∀ k : ℕ,
      α * θ₁ / 2 * Eg k ≤ Ef k - Ef (k + 1) + α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2 := fun k ↦ by
    have hpt : ∀ pref : Fin k → Ω,
        α * θ₁ / 2 * ‖gradient f (fimLBFGSIterate w0 H gradOracle α k pref)‖ ^ 2 ≤
          f (fimLBFGSIterate w0 H gradOracle α k pref) -
            pmfExpect μ (fun s ↦
              f (fimLBFGSIterate w0 H gradOracle α (k + 1)
                (Fin.snoc (α := fun _ ↦ Ω) pref s))) +
            α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2 := fun pref ↦ by
      simp_rw [fimLBFGSIterate_snoc]
      exact hone_step (fimLBFGSIterate w0 H gradOracle α k pref) (H k pref) (hH k pref)
    have hm := trajExpect_mono μ hpt
    rw [trajExpect_const_mul, trajExpect_add, trajExpect_sub] at hm
    have hconst : trajExpect μ (fun _ : Fin k → Ω ↦ α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2) =
        α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2 := by
      have h0 := trajExpect_prefix μ (Nat.zero_le k)
        (fun _ : Fin 0 → Ω ↦ α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2)
      simpa using h0
    have hsucc : trajExpect μ (fun pref : Fin k → Ω ↦
        pmfExpect μ (fun s ↦
          f (fimLBFGSIterate w0 H gradOracle α (k + 1)
            (Fin.snoc (α := fun _ ↦ Ω) pref s)))) = Ef (k + 1) :=
      (trajExpect_succ μ
        (fun traj : Fin (k + 1) → Ω ↦ f (fimLBFGSIterate w0 H gradOracle α (k + 1) traj))).symm
    rw [hconst, hsucc] at hm
    exact hm
  -- Step 3: Telescope the sum from 0 to T - 1
  have hsum_le :
      α * θ₁ / 2 * ∑ k ∈ Finset.range T, Eg k ≤
        (Ef 0 - Ef T) + (T : ℝ) * (α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2) := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ hstep_tot k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' Ef T] at h1
    exact h1
  have hEf0 : Ef 0 = f w0 := by
    simp [Ef]
  have hEfT : fStar ≤ Ef T := by
    have h0 := trajExpect_mono μ (t := T) (φ := fun _ ↦ fStar)
      (ψ := fun traj ↦ f (fimLBFGSIterate w0 H gradOracle α T traj))
      (fun traj ↦ hlower _)
    have hconst : trajExpect μ (fun _ : Fin T → Ω ↦ fStar) = fStar := by
      have h := trajExpect_prefix μ (Nat.zero_le T) (fun _ : Fin 0 → Ω ↦ fStar)
      simpa using h
    linarith
  -- Step 4: Identify `avgExpectedGradNormSq` with `(1 / T) ∑_{k < T} Eg k`
  have havg_eq : avgExpectedGradNormSq μ f w0 H gradOracle α T =
      ((T : ℝ))⁻¹ * ∑ k ∈ Finset.range T, Eg k := by
    unfold avgExpectedGradNormSq
    rw [trajExpect_const_mul, trajExpect_sum]
    congr 1
    have hterm :
        (∑ t : Fin T,
          trajExpect μ (fun traj : Fin T → Ω ↦
            ‖gradient f (fimLBFGSIterate w0 H gradOracle α t.1
              (fun i : Fin t.1 ↦ traj (Fin.castLE (le_of_lt t.2) i)))‖ ^ 2)) =
        ∑ t : Fin T, Eg t.1 :=
      Finset.sum_congr rfl fun t _ ↦
        trajExpect_prefix μ (le_of_lt t.2)
          (fun pref : Fin t.1 → Ω ↦ ‖gradient f (fimLBFGSIterate w0 H gradOracle α t.1 pref)‖ ^ 2)
    rw [hterm, Fin.sum_univ_eq_sum_range]
  rw [havg_eq]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hscale_pos : 0 < α * θ₁ * (T : ℝ) / 2 := by positivity
  have hbound_sum :
      α * θ₁ / 2 * ∑ k ∈ Finset.range T, Eg k ≤
        (f w0 - fStar) + (T : ℝ) * (α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hbound_sum (le_of_lt hscale_pos)
  have hlhs_eq :
      (α * θ₁ / 2 * ∑ k ∈ Finset.range T, Eg k) / (α * θ₁ * (T : ℝ) / 2) =
        ((T : ℝ))⁻¹ * ∑ k ∈ Finset.range T, Eg k := by
    field_simp [ne_of_gt hα_pos, ne_of_gt hθ₁, ne_of_gt hT_pos]
  have hrhs_eq :
      ((f w0 - fStar) + (T : ℝ) * (α ^ 2 * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / 2)) /
        (α * θ₁ * (T : ℝ) / 2) =
      α * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / θ₁ + 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)) := by
    field_simp [ne_of_gt hα_pos, ne_of_gt hθ₁, ne_of_gt hT_pos]
    ring
  linarith

/-- **Theorem 2 asymptotic limit (`T → ∞`, `main.tex:515`)**: Under the hypotheses of
`theorem_2_nonconvex`, the upper bound converges to `(α θ₂² γ² Λ) / θ₁` as `T → ∞`, and
`limsup_{T → ∞} 𝔼[(1 / T) ∑_{t=0}^{T-1} ‖∇ f(ω_t)‖²] ≤ (α θ₂² γ² Λ) / θ₁`. -/
public theorem theorem_2_nonconvex_asymptotic {Ω : Type*} [Fintype Ω] {d : ℕ}
    (μ : PMF Ω) {Λ : ℝ≥0} (hΛ : 0 < (Λ : ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_smooth : IsSmooth Λ f)
    (fStar : ℝ) (hlower : ∀ w, fStar ≤ f w)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ η : ℝ} (hη : 0 < η)
    (hvar : ∀ w, pmfExpect μ (fun s ↦ ‖gradOracle s w‖ ^ 2) ≤ γ ^ 2 + η * ‖gradient f w‖ ^ 2)
    (hunbiased : ∀ w, pmfExpectVec μ (fun s ↦ gradOracle s w) = gradient f w)
    {θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ k pref, SpectralBounds θ₁ θ₂ (H k pref))
    (hα_pos : 0 < α) (hα_lt : α < θ₁ / (θ₂ ^ 2 * η * (Λ : ℝ)))
    (w0 : EuclideanSpace ℝ (Fin d)) :
    let C := α * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / θ₁
    Filter.Tendsto (fun T : ℕ ↦ C + 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)))
      Filter.atTop (𝓝 C) ∧
      Filter.limsup (fun T : ℕ ↦ avgExpectedGradNormSq μ f w0 H gradOracle α T)
        Filter.atTop ≤ C := by
  intro C
  have htend_inv : Filter.Tendsto (fun T : ℕ ↦ ((T : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend_tail :
      Filter.Tendsto (fun T : ℕ ↦ 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)))
        Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto
        (fun T : ℕ ↦ (2 * (f w0 - fStar) / (α * θ₁)) * ((T : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
      simpa using htend_inv.const_mul (2 * (f w0 - fStar) / (α * θ₁))
    refine hmul.congr fun T ↦ ?_
    ring
  have htend :
      Filter.Tendsto (fun T : ℕ ↦ C + 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)))
        Filter.atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).add htend_tail
  refine ⟨htend, ?_⟩
  let u : ℕ → ℝ := fun T ↦ avgExpectedGradNormSq μ f w0 H gradOracle α T
  have hu_nonneg : ∀ T : ℕ, 0 ≤ u T := fun T ↦ by
    unfold u avgExpectedGradNormSq
    have hpt : ∀ traj : Fin T → Ω,
        (0 : ℝ) ≤ ((T : ℝ))⁻¹ * ∑ t : Fin T,
          ‖gradient f (fimLBFGSIterate w0 H gradOracle α t.1
            (fun i : Fin t.1 ↦ traj (Fin.castLE (le_of_lt t.2) i)))‖ ^ 2 := fun traj ↦ by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    have hm := trajExpect_mono μ hpt
    have hzero : trajExpect μ (fun _ : Fin T → Ω ↦ (0 : ℝ)) = 0 := by
      have h := trajExpect_prefix μ (Nat.zero_le T) (fun _ : Fin 0 → Ω ↦ (0 : ℝ))
      simpa using h
    linarith
  have hbdd_below : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun T ↦ hu_nonneg T)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev1 : ∀ᶠ T : ℕ in Filter.atTop,
      C + 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)) ≤ C + ε :=
    htend.eventually (Iic_mem_nhds (by linarith))
  have hev2 : ∀ᶠ T : ℕ in Filter.atTop, 0 < T :=
    Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ hT⟩
  refine Filter.limsup_le_of_le hbdd_below ((hev1.and hev2).mono fun T ⟨hT1, hT2⟩ ↦ ?_)
  have hbound := theorem_2_nonconvex μ hΛ f hf_smooth fStar hlower gradOracle hη hvar hunbiased
    hθ₁ hθ₁₂ H hH hα_pos hα_lt w0 hT2
  exact le_trans hbound hT1

/-- **End-to-end wiring of Repaired Lemma 2 and Theorem 2**: Given an L-BFGS trajectory whose
stored curvature pairs satisfy the positive curvature condition `CurvaturePairCondition λ L`
(`0 < λ ≤ L`, restored per `main.tex:800`), there exist explicit constants `0 < θ₁ ≤ θ₂` such
that Theorem 2's finite-horizon bound holds for every `α ∈ (0, θ₁ / (θ₂² η Λ))` and `T > 0`. -/
public theorem theorem_2_fim_lbfgs_end_to_end {Ω : Type*} [Fintype Ω] {d m : ℕ}
    (hd : 1 ≤ d) (μ : PMF Ω) {lam L : ℝ} {Λ : ℝ≥0}
    (hlam : 0 < lam) (hlamL : lam ≤ L) (hΛ : 0 < (Λ : ℝ))
    {H0 B0 : Matrix (Fin d) (Fin d) ℝ} (hH0 : SpectralBounds lam L H0) (hH0B0 : H0 * B0 = 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_smooth : IsSmooth Λ f)
    (fStar : ℝ) (hlower : ∀ w, fStar ≤ f w)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {γ η : ℝ} (hη : 0 < η)
    (hvar : ∀ w, pmfExpect μ (fun s ↦ ‖gradOracle s w‖ ^ 2) ≤ γ ^ 2 + η * ‖gradient f w‖ ^ 2)
    (hunbiased : ∀ w, pmfExpectVec μ (fun s ↦ gradOracle s w) = gradient f w)
    (hist : (k : ℕ) → (Fin k → Ω) →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hhist : ∀ k pref p, p ∈ hist k pref → CurvaturePairCondition lam L p.1 p.2)
    (w0 : EuclideanSpace ℝ (Fin d)) :
    ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ ≤ θ₂ ∧
      ∀ α : ℝ, 0 < α → α < θ₁ / (θ₂ ^ 2 * η * (Λ : ℝ)) →
        ∀ T : ℕ, 0 < T →
          let H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ :=
            fun k pref ↦ lbfgsInv B0 (lbfgsMemoryWindow m (hist k pref))
          avgExpectedGradNormSq μ f w0 H gradOracle α T ≤
            α * θ₂ ^ 2 * γ ^ 2 * (Λ : ℝ) / θ₁ + 2 * (f w0 - fStar) / (α * θ₁ * (T : ℝ)) := by
  have h0 := lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0 []
    (Nat.zero_le m) (by simp)
  refine ⟨lbfgsThetaLower d m L, lbfgsThetaUpper d m lam L, h0.1, h0.2.1,
    fun α hα_pos hα_lt T hT ↦ ?_⟩
  let H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ :=
    fun k pref ↦ lbfgsInv B0 (lbfgsMemoryWindow m (hist k pref))
  have hH : ∀ k pref,
      SpectralBounds (lbfgsThetaLower d m L) (lbfgsThetaUpper d m lam L) (H k pref) :=
    fun k pref ↦
      (lbfgsInv_spectralBounds_explicit (m := m) hd hlam hlamL hH0 hH0B0
        (lbfgsMemoryWindow m (hist k pref)) (lbfgsMemoryWindow_length_le m (hist k pref))
        (fun p hp ↦ hhist k pref p (lbfgsMemoryWindow_mem hp))).2.2
  exact theorem_2_nonconvex μ hΛ f hf_smooth fStar hlower gradOracle hη hvar hunbiased
    h0.1 h0.2.1 H hH hα_pos hα_lt w0 hT

end Papers.arxiv_2110_07567
