module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.SubsampledGradMoments
public import Papers.arxiv_2107_08763.RdpToDp

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Last-Iterate Projected SGD Convergence and Privacy-Convergence Tradeoffs of CLDP-SGD

This module formalizes the Shamir–Zhang last-iterate projected stochastic subgradient descent
convergence bound, $T$-round adaptive subsampled-shuffle Rényi differential privacy composition,
and the combined privacy-convergence guarantees of CLDP-SGD in Girgis, Data, and Diggavi,
*Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed Learning*
(`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.sgdTraj`, `Papers.arxiv_2107_08763.sgdPathProb`,
  `Papers.arxiv_2107_08763.sgdExpect`,
  `Papers.arxiv_2107_08763.stochastic_proj_subgrad_last_iterate_le`:
  last-iterate projected stochastic subgradient descent rate
  $\mathbb{E}[F(\theta_T)] - F(\theta^*) \le 2 D G \frac{2 + \log T}{\sqrt{T}}$ after $T \ge 1$
  projected subgradient updates.
- `Papers.arxiv_2107_08763.iteratedSubsampledShuffleMech`,
  `Papers.arxiv_2107_08763.isDiscreteMarkovKernel_iteratedSubsampledShuffleMech`,
  `Papers.arxiv_2107_08763.isRenyiDP_iteratedSubsampledShuffleMech`:
  $T$-round adaptive subsampled-shuffle mechanism and its $(\lambda, T \varepsilon(\lambda))$-RDP
  guarantee.
- `Papers.arxiv_2107_08763.sgdPathProb_eq_iteratedSubsampledShuffleMech`,
  `Papers.arxiv_2107_08763.sgdExpect_eq_sum_iteratedSubsampledShuffleMech`:
  exact transcript-law and expectation bridge between `sgdPathProb`/`sgdExpect` and
  `iteratedSubsampledShuffleMech`.
- `Papers.arxiv_2107_08763.cldpSgdOptimalEps`,
  `Papers.arxiv_2107_08763.bddBelow_cldpSgdOptimalEps`,
  `Papers.arxiv_2107_08763.cldpSgdOptimalEps_le`,
  `Papers.arxiv_2107_08763.cldpSgd_privacy_and_convergence`:
  optimal $(\varepsilon, \delta)$-DP conversion over integer orders $\lambda \ge 2$ and combined
  $(\varepsilon, \delta)$-DP + $T$-step last-iterate ERM convergence guarantees for CLDP-SGD.

## Source correspondence

From `arXiv:2107.08763v1`:
- `preliminaries.tex:62-79` (``, Algorithm 1):
  `sgdTraj`, `sgdPathProb`, `sgdExpect`, `iteratedSubsampledShuffleMech`,
  `sgdPathProb_eq_iteratedSubsampledShuffleMech`,
  `sgdExpect_eq_sum_iteratedSubsampledShuffleMech`.
- `app_optimization_performance.tex:31-36` (``, Lemma 9 / Section 8):
  `stochastic_proj_subgrad_last_iterate_le`.
- `main_results.tex:49-64`, `app_optimization_performance.tex:37-43`
  (``, ``, Theorem 3 / Section 8):
  `isRenyiDP_iteratedSubsampledShuffleMech`, `cldpSgdOptimalEps`, `bddBelow_cldpSgdOptimalEps`,
  `cldpSgdOptimalEps_le`, `cldpSgd_privacy_and_convergence`.

## Formalization Notes

None (Lemma 8's intermediate variance step is repaired in `SubsampledGradMoments.lean`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory InformationTheory Optimization
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2107_08763

/-! ### 1. Shamir–Zhang Last-Iterate Projected SGD Convergence -/

section ShamirZhangSgd

/-- Discrete finite-horizon stochastic projected subgradient descent dynamics: starting from a
deterministic $\theta_0 \in \mathcal{C}$, at round $t \in \{0, \dots, T - 1\}$ (with step size
$\eta_t$), given state $\theta_t$ the oracle draws a finite random outcome $\omega_t : \Omega$
with probability `stepProb t θ_t ω_t` and outputs vector `gradVal t θ_t ω_t`, updating
$\theta_{t+1} = \Pi_{\mathcal{C}}(\theta_t - \eta_t \cdot
\mathrm{gradVal}\,t\,\theta_t\,\omega_t)$. -/
noncomputable def sgdTraj {d : ℕ} {Ω : Type*} (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → Ω) → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀
  | t + 1, ω =>
    let θt := sgdTraj Cset η gradVal θ₀ t (fun i ↦ ω i.castSucc)
    cldpSgdStep Cset (η t) (gradVal t θt (ω (Fin.last t))) θt

/-- Trajectory path probability up to step `t` under step kernels `stepProb`. -/
noncomputable def sgdPathProb {d : ℕ} {Ω : Type*} (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → Ω) → ℝ
  | 0, _ => 1
  | t + 1, ω =>
    let prev : Fin t → Ω := fun i ↦ ω i.castSucc
    let θt := sgdTraj Cset η gradVal θ₀ t prev
    sgdPathProb Cset η gradVal stepProb θ₀ t prev * stepProb t θt (ω (Fin.last t))

/-- Expected value of a function `φ` evaluated at the `t`-th iterate `θ_t`. -/
noncomputable def sgdExpect {d : ℕ} {Ω : Type*} [Fintype Ω]
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ ω : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t ω * φ (sgdTraj Cset η gradVal θ₀ t ω)

/-- Every iterate `sgdTraj ... t ω` lies in `Cset` when `θ₀ ∈ Cset` and `Cset` is closed and
convex. -/
lemma sgdTraj_mem {d : ℕ} {Ω : Type*} {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Cset) (hconv : Convex ℝ Cset)
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Cset) :
    ∀ (t : ℕ) (ω : Fin t → Ω), sgdTraj Cset η gradVal θ₀ t ω ∈ Cset
  | 0, _ => hθ₀
  | _ + 1, _ => metricProj_mem ⟨θ₀, hθ₀⟩ hclosed hconv _

/-- `sgdPathProb` is nonnegative whenever every `stepProb t θ` is a probability distribution. -/
lemma sgdPathProb_nonneg {d : ℕ} {Ω : Type*} [Fintype Ω]
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hprob : ∀ t θ, IsProbDist (stepProb t θ))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ (t : ℕ) (ω : Fin t → Ω), 0 ≤ sgdPathProb Cset η gradVal stepProb θ₀ t ω
  | 0, _ => zero_le_one
  | t + 1, _ =>
    mul_nonneg (sgdPathProb_nonneg Cset η gradVal hprob θ₀ t _) ((hprob t _).nonneg _)

/-- `sgdPathProb` sums to `1` over `Fin t → Ω`. -/
lemma sum_sgdPathProb_eq_one {d : ℕ} {Ω : Type*} [Fintype Ω]
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hprob : ∀ t θ, IsProbDist (stepProb t θ))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, ∑ ω : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t ω = 1
  | 0 => by simp [sgdPathProb]
  | t + 1 => by
    let e : (Fin (t + 1) → Ω) ≃ (Fin t → Ω) × Ω :=
      { toFun := fun ω ↦ (fun i ↦ ω i.castSucc, ω (Fin.last t))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun ω ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨prev, last⟩ ↦ Prod.ext (by ext j; simp) (by simp) }
    have heq := Fintype.sum_equiv e (fun ω : Fin (t + 1) → Ω ↦
        sgdPathProb Cset η gradVal stepProb θ₀ (t + 1) ω)
      (fun p ↦ sgdPathProb Cset η gradVal stepProb θ₀ t p.1 *
        stepProb t (sgdTraj Cset η gradVal θ₀ t p.1) p.2) (fun _ ↦ rfl)
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hprob t _).sum_eq_one, mul_one]
    exact sum_sgdPathProb_eq_one Cset η gradVal hprob θ₀ t

/-- Conditioning tower step: expectation of a function of `(θ_t, ω_t)` over `Fin (t + 1) → Ω`. -/
private lemma sum_sgdPathProb_succ {d : ℕ} {Ω : Type*} [Fintype Ω]
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ψ : (Fin t → Ω) → Ω → ℝ) :
    ∑ ω : Fin (t + 1) → Ω,
        sgdPathProb Cset η gradVal stepProb θ₀ (t + 1) ω *
          ψ (fun i ↦ ω i.castSucc) (ω (Fin.last t)) =
      ∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
        ∑ last : Ω, stepProb t (sgdTraj Cset η gradVal θ₀ t prev) last * ψ prev last := by
  let e : (Fin (t + 1) → Ω) ≃ (Fin t → Ω) × Ω :=
    { toFun := fun ω ↦ (fun i ↦ ω i.castSucc, ω (Fin.last t))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun ω ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun ⟨prev, last⟩ ↦ Prod.ext (by ext j; simp) (by simp) }
  have heq := Fintype.sum_equiv e (fun ω : Fin (t + 1) → Ω ↦
      sgdPathProb Cset η gradVal stepProb θ₀ (t + 1) ω *
        ψ (fun i ↦ ω i.castSucc) (ω (Fin.last t)))
    (fun p ↦ (sgdPathProb Cset η gradVal stepProb θ₀ t p.1 *
      stepProb t (sgdTraj Cset η gradVal θ₀ t p.1) p.2) * ψ p.1 p.2) (fun _ ↦ rfl)
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun prev _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun last _ ↦ by ring

/-- Marginalizing out the last `m` steps when a functional depends only on the first `t` steps. -/
private lemma sum_sgdPathProb_prefix {d : ℕ} {Ω : Type*} [Fintype Ω]
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ) (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    {stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hprob : ∀ t θ, IsProbDist (stepProb t θ))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (φ : (Fin t → Ω) → ℝ) :
    ∀ m : ℕ,
      ∑ ω : Fin (t + m) → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ (t + m) ω *
            φ (fun i : Fin t ↦ ω ⟨i.1, by omega⟩) =
        ∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev * φ prev
  | 0 => rfl
  | m + 1 => by
    have hcast :
        (∑ ω : Fin (t + (m + 1)) → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ (t + (m + 1)) ω *
            φ (fun i : Fin t ↦ ω ⟨i.1, by omega⟩)) =
        (∑ ω : Fin ((t + m) + 1) → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ ((t + m) + 1) ω *
            φ (fun i : Fin t ↦ ω ⟨i.1, by omega⟩)) := by
      have h : t + (m + 1) = (t + m) + 1 := by omega
      cases h; rfl
    rw [hcast]
    have hsucc := sum_sgdPathProb_succ Cset η gradVal stepProb θ₀ (t + m)
      (fun prev _ ↦ φ (fun i : Fin t ↦ prev ⟨i.1, by omega⟩))
    have hlhs :
        (∑ ω : Fin ((t + m) + 1) → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ ((t + m) + 1) ω *
            φ (fun i : Fin t ↦ ω ⟨i.1, by omega⟩)) =
        (∑ ω : Fin ((t + m) + 1) → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ ((t + m) + 1) ω *
            φ (fun i : Fin t ↦ (fun j : Fin (t + m) ↦ ω j.castSucc) ⟨i.1, by omega⟩)) :=
      rfl
    rw [hlhs, hsucc]
    have hinner : ∀ prev : Fin (t + m) → Ω,
        ∑ last : Ω,
          stepProb (t + m) (sgdTraj Cset η gradVal θ₀ (t + m) prev) last *
            φ (fun i : Fin t ↦ prev ⟨i.1, by omega⟩) =
        φ (fun i : Fin t ↦ prev ⟨i.1, by omega⟩) := fun prev ↦ by
      rw [← Finset.sum_mul, (hprob (t + m) _).sum_eq_one, one_mul]
    simp_rw [hinner]
    exact sum_sgdPathProb_prefix Cset η gradVal hprob θ₀ t φ m

/-- One-step expected Lyapunov inequality for projected stochastic subgradient descent relative
to any reference point `y` measurable w.r.t.\ the history `prev : Fin s → Ω` (`s ≤ t`):
$$\mathbb{E}[\|\theta_{t+1} - y\|^2] \le \mathbb{E}[\|\theta_t - y\|^2]
- 2 \eta_t \mathbb{E}[F(\theta_t) - F(y)] + \eta_t^2 G^2.$$ -/
private lemma sgd_one_step_lyapunov {d : ℕ} {Ω : Type*} [Fintype Ω]
    {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Cset) (hconv : Convex ℝ Cset)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℕ → ℝ} {gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Cset)
    {G : ℝ}
    (hprob : ∀ t θ, IsProbDist (stepProb t θ))
    (hunb : ∀ t, ∀ θ ∈ Cset,
      ∃ g ∈ subdiffOn Cset F θ,
        ∀ j : Fin d, ∑ ω : Ω, stepProb t θ ω * (gradVal t θ ω).ofLp j = g.ofLp j)
    (hsec : ∀ t, ∀ θ ∈ Cset, ∑ ω : Ω, stepProb t θ ω * ‖gradVal t θ ω‖ ^ 2 ≤ G ^ 2)
    {s t : ℕ} (hst : s ≤ t) (hη : 0 ≤ η t)
    (y : (Fin s → Ω) → EuclideanSpace ℝ (Fin d)) (hy : ∀ p, y p ∈ Cset) :
    (∑ ω : Fin (t + 1) → Ω,
        sgdPathProb Cset η gradVal stepProb θ₀ (t + 1) ω *
          ‖sgdTraj Cset η gradVal θ₀ (t + 1) ω - y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)‖ ^ 2) ≤
      (∑ ω : Fin t → Ω,
        sgdPathProb Cset η gradVal stepProb θ₀ t ω *
          ‖sgdTraj Cset η gradVal θ₀ t ω - y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)‖ ^ 2) -
      2 * η t *
        (∑ ω : Fin t → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ t ω *
            (F (sgdTraj Cset η gradVal θ₀ t ω) - F (y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)))) +
      (η t) ^ 2 * G ^ 2 := by
  have hlhs_succ := sum_sgdPathProb_succ Cset η gradVal stepProb θ₀ t
    (fun prev last ↦
      ‖cldpSgdStep Cset (η t) (gradVal t (sgdTraj Cset η gradVal θ₀ t prev) last)
        (sgdTraj Cset η gradVal θ₀ t prev) - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2)
  have hlhs_eq :
      (∑ ω : Fin (t + 1) → Ω,
        sgdPathProb Cset η gradVal stepProb θ₀ (t + 1) ω *
          ‖sgdTraj Cset η gradVal θ₀ (t + 1) ω - y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)‖ ^ 2) =
      ∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
        ∑ last : Ω, stepProb t (sgdTraj Cset η gradVal θ₀ t prev) last *
          ‖cldpSgdStep Cset (η t) (gradVal t (sgdTraj Cset η gradVal θ₀ t prev) last)
            (sgdTraj Cset η gradVal θ₀ t prev) - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2 :=
    hlhs_succ
  rw [hlhs_eq]
  -- Bound the inner conditional expectation for each prefix `prev : Fin t → Ω`.
  have hcond : ∀ prev : Fin t → Ω,
      ∑ last : Ω, stepProb t (sgdTraj Cset η gradVal θ₀ t prev) last *
        ‖cldpSgdStep Cset (η t) (gradVal t (sgdTraj Cset η gradVal θ₀ t prev) last)
          (sgdTraj Cset η gradVal θ₀ t prev) - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2 ≤
      ‖sgdTraj Cset η gradVal θ₀ t prev - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2 -
        2 * η t * (F (sgdTraj Cset η gradVal θ₀ t prev) -
          F (y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩))) +
        (η t) ^ 2 * G ^ 2 := by
    intro prev
    set θ := sgdTraj Cset η gradVal θ₀ t prev
    set y₀ := y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)
    have hθ_mem : θ ∈ Cset := sgdTraj_mem hclosed hconv η gradVal hθ₀ t prev
    have hy₀_mem : y₀ ∈ Cset := hy _
    obtain ⟨g, hg_sub, hg_mean⟩ := hunb t θ hθ_mem
    have hproj_step : ∀ last : Ω,
        ‖cldpSgdStep Cset (η t) (gradVal t θ last) θ - y₀‖ ^ 2 ≤
          ‖θ - y₀‖ ^ 2 - 2 * η t * ⟪gradVal t θ last, θ - y₀⟫_ℝ +
            (η t) ^ 2 * ‖gradVal t θ last‖ ^ 2 := by
      intro last
      have hlip := (lipschitzWith_one_metricProj Cset).dist_le_mul (θ - η t • gradVal t θ last) y₀
      rw [metricProj_eq_self hy₀_mem, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
      have hsq : ‖cldpSgdStep Cset (η t) (gradVal t θ last) θ - y₀‖ ^ 2 ≤
          ‖(θ - y₀) - η t • gradVal t θ last‖ ^ 2 := by
        have hrew : θ - η t • gradVal t θ last - y₀ = (θ - y₀) - η t • gradVal t θ last := by abel
        rw [← hrew]
        exact sq_le_sq'
          (by linarith [norm_nonneg (cldpSgdStep Cset (η t) (gradVal t θ last) θ - y₀),
            norm_nonneg (θ - η t • gradVal t θ last - y₀)]) hlip
      calc
        ‖cldpSgdStep Cset (η t) (gradVal t θ last) θ - y₀‖ ^ 2
          ≤ ‖(θ - y₀) - η t • gradVal t θ last‖ ^ 2 := hsq
        _ = ‖θ - y₀‖ ^ 2 - 2 * ⟪θ - y₀, η t • gradVal t θ last⟫_ℝ +
              ‖η t • gradVal t θ last‖ ^ 2 := norm_sub_sq_real _ _
        _ = ‖θ - y₀‖ ^ 2 - 2 * η t * ⟪gradVal t θ last, θ - y₀⟫_ℝ +
              (η t) ^ 2 * ‖gradVal t θ last‖ ^ 2 := by
            rw [real_inner_smul_right, real_inner_comm (θ - y₀), norm_smul,
              Real.norm_of_nonneg hη, mul_pow]
            ring
    have hinner_eq :
        ∑ last : Ω, stepProb t θ last * ⟪gradVal t θ last, θ - y₀⟫_ℝ = ⟪g, θ - y₀⟫_ℝ := by
      have hcoord : ∀ last : Ω,
          stepProb t θ last * ⟪gradVal t θ last, θ - y₀⟫_ℝ =
            ∑ j : Fin d, (θ - y₀).ofLp j * (stepProb t θ last * (gradVal t θ last).ofLp j) := by
        intro last
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, hg_mean j]
      simp only [RCLike.inner_apply, conj_trivial]
    have hsub_ineq : F θ - F y₀ ≤ ⟪g, θ - y₀⟫_ℝ := by
      have h1 := (mem_subdiffOn_iff hθ_mem).mp hg_sub y₀ hy₀_mem
      have h2 : ⟪g, y₀ - θ⟫_ℝ = -⟪g, θ - y₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith
    calc
      ∑ last : Ω, stepProb t θ last *
          ‖cldpSgdStep Cset (η t) (gradVal t θ last) θ - y₀‖ ^ 2
        ≤ ∑ last : Ω, stepProb t θ last *
            (‖θ - y₀‖ ^ 2 - 2 * η t * ⟪gradVal t θ last, θ - y₀⟫_ℝ +
              (η t) ^ 2 * ‖gradVal t θ last‖ ^ 2) :=
          Finset.sum_le_sum fun last _ ↦
            mul_le_mul_of_nonneg_left (hproj_step last) ((hprob t θ).nonneg last)
      _ = (∑ last : Ω, stepProb t θ last) * ‖θ - y₀‖ ^ 2 -
            2 * η t * (∑ last : Ω, stepProb t θ last * ⟪gradVal t θ last, θ - y₀⟫_ℝ) +
            (η t) ^ 2 * (∑ last : Ω, stepProb t θ last * ‖gradVal t θ last‖ ^ 2) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_mul, Finset.mul_sum]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun last _ ↦ by ring
          · refine Finset.sum_congr rfl fun last _ ↦ by ring
      _ = ‖θ - y₀‖ ^ 2 - 2 * η t * ⟪g, θ - y₀⟫_ℝ +
            (η t) ^ 2 * (∑ last : Ω, stepProb t θ last * ‖gradVal t θ last‖ ^ 2) := by
          rw [(hprob t θ).sum_eq_one, one_mul, hinner_eq]
      _ ≤ ‖θ - y₀‖ ^ 2 - 2 * η t * (F θ - F y₀) + (η t) ^ 2 * G ^ 2 := by
          have h1 : 2 * η t * (F θ - F y₀) ≤ 2 * η t * ⟪g, θ - y₀⟫_ℝ :=
            mul_le_mul_of_nonneg_left hsub_ineq (by linarith)
          have h2 : (η t) ^ 2 * (∑ last : Ω, stepProb t θ last * ‖gradVal t θ last‖ ^ 2) ≤
              (η t) ^ 2 * G ^ 2 :=
            mul_le_mul_of_nonneg_left (hsec t θ hθ_mem) (sq_nonneg _)
          linarith
  calc
    ∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
        ∑ last : Ω, stepProb t (sgdTraj Cset η gradVal θ₀ t prev) last *
          ‖cldpSgdStep Cset (η t) (gradVal t (sgdTraj Cset η gradVal θ₀ t prev) last)
            (sgdTraj Cset η gradVal θ₀ t prev) - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2
      ≤ ∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
          (‖sgdTraj Cset η gradVal θ₀ t prev - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2 -
            2 * η t * (F (sgdTraj Cset η gradVal θ₀ t prev) -
              F (y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩))) +
            (η t) ^ 2 * G ^ 2) :=
        Finset.sum_le_sum fun prev _ ↦
          mul_le_mul_of_nonneg_left (hcond prev)
            (sgdPathProb_nonneg Cset η gradVal hprob θ₀ t prev)
    _ = (∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
            ‖sgdTraj Cset η gradVal θ₀ t prev - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2) -
          2 * η t * (∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
            (F (sgdTraj Cset η gradVal θ₀ t prev) -
              F (y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)))) +
          (∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev) *
            ((η t) ^ 2 * G ^ 2) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun prev _ ↦ by ring
    _ = (∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
            ‖sgdTraj Cset η gradVal θ₀ t prev - y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)‖ ^ 2) -
          2 * η t * (∑ prev : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t prev *
            (F (sgdTraj Cset η gradVal θ₀ t prev) -
              F (y (fun i : Fin s ↦ prev ⟨i.1, by omega⟩)))) +
          (η t) ^ 2 * G ^ 2 := by
        rw [sum_sgdPathProb_eq_one Cset η gradVal hprob θ₀ t, one_mul]

/-- Harmonic sum bound: for every `m ≥ 1`,
`∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹ ≤ 1 + Real.log m`. -/
private lemma sum_inv_Icc_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, ((i : ℝ)⁻¹) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have hlog_inv := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
          rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog_inv
          rw [Real.log_div hk1_pos.ne' hk_pos.ne']
          linarith
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast
          field_simp [hk1_pos.ne']
          ring
        linarith
      linarith [ih hk1]

/-- Inverse square-root tail sum bound: for all `1 ≤ a ≤ T`,
`∑ t ∈ Finset.Icc a T, (Real.sqrt t)⁻¹ ≤ 2 * (Real.sqrt T - Real.sqrt (a - 1))`. -/
private lemma sum_inv_sqrt_Icc_le {a T : ℕ} (ha : 1 ≤ a) (haT : a ≤ T) :
    ∑ t ∈ Finset.Icc a T, (Real.sqrt (t : ℝ))⁻¹ ≤
      2 * (Real.sqrt (T : ℝ) - Real.sqrt ((a - 1 : ℕ) : ℝ)) := by
  have hterm : ∀ t : ℕ, 1 ≤ t →
      (Real.sqrt (t : ℝ))⁻¹ ≤ 2 * (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hsub : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]; ring
    have hdiff_mul :
        (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) *
          (Real.sqrt (t : ℝ) + Real.sqrt ((t - 1 : ℕ) : ℝ)) = 1 := by
      have h1 : (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) *
          (Real.sqrt (t : ℝ) + Real.sqrt ((t - 1 : ℕ) : ℝ)) =
          Real.sqrt (t : ℝ) ^ 2 - Real.sqrt ((t - 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt ht_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), hsub]
    have hsum_le : Real.sqrt (t : ℝ) + Real.sqrt ((t - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
      have hle : Real.sqrt ((t - 1 : ℕ) : ℝ) ≤ Real.sqrt (t : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le t 1)
      linarith
    have hsum_pos : 0 < Real.sqrt (t : ℝ) + Real.sqrt ((t - 1 : ℕ) : ℝ) := by
      linarith [Real.sqrt_nonneg ((t - 1 : ℕ) : ℝ)]
    calc
      (Real.sqrt (t : ℝ))⁻¹ = 2 / (2 * Real.sqrt (t : ℝ)) := by field_simp [hsqrt_pos.ne']
      _ ≤ 2 / (Real.sqrt (t : ℝ) + Real.sqrt ((t - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hsum_pos hsum_le
      _ = 2 * (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
          field_simp [hsum_pos.ne']
          linarith [hdiff_mul]
  calc
    ∑ t ∈ Finset.Icc a T, (Real.sqrt (t : ℝ))⁻¹
      ≤ ∑ t ∈ Finset.Icc a T, 2 * (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun t ht ↦ hterm t (ha.trans (Finset.mem_Icc.mp ht).1)
    _ = 2 * ∑ t ∈ Finset.Icc a T, (Real.sqrt (t : ℝ) - Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = 2 * (Real.sqrt (T : ℝ) - Real.sqrt ((a - 1 : ℕ) : ℝ)) := by
        congr 1
        induction T, haT using Nat.le_induction with
        | base =>
          simp [Finset.Icc_self]
        | succ m hm ih =>
          have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          ring

/-- Tight Shamir–Zhang suffix-averaging bound at iterate `T - 1` across `T ≥ 1` iterates
`0, ..., T - 1`:
`sgdExpect ... (T - 1) F - F θStar ≤ (3 + (3 / 2) * Real.log T) * (D * G / Real.sqrt T)`. -/
private lemma sgdExpect_pred_sub_le {d : ℕ} {Ω : Type*} [Fintype Ω]
    {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Cset) (hconv : Convex ℝ Cset)
    {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (hdiam : ∀ x ∈ Cset, ∀ y ∈ Cset, ‖x - y‖ ≤ D)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Cset) (hθStar : θStar ∈ Cset)
    (hprob : ∀ t θ, IsProbDist (stepProb t θ))
    (hunb : ∀ t, ∀ θ ∈ Cset,
      ∃ g ∈ subdiffOn Cset F θ,
        ∀ j : Fin d, ∑ ω : Ω, stepProb t θ ω * (gradVal t θ ω).ofLp j = g.ofLp j)
    (hsec : ∀ t, ∀ θ ∈ Cset, ∑ ω : Ω, stepProb t θ ω * ‖gradVal t θ ω‖ ^ 2 ≤ G ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    let η : ℕ → ℝ := fun t ↦ D / (G * Real.sqrt ((t + 1 : ℕ) : ℝ))
    sgdExpect Cset η gradVal stepProb θ₀ (T - 1) F - F θStar ≤
      (3 + (3 / 2) * Real.log (T : ℝ)) * (D * G / Real.sqrt (T : ℝ)) := by
  intro η
  have hη_pos : ∀ t : ℕ, 0 < η t := fun t ↦ by
    dsimp [η]; positivity
  -- Define `e i := E[F(θ_i)]` for `0 ≤ i ≤ T - 1`.
  let e : ℕ → ℝ := fun i ↦ sgdExpect Cset η gradVal stepProb θ₀ i F
  -- Key suffix-average bound (Shamir–Zhang 2013 eq. (6)): keeping `a s := E[‖θ_s - y‖^2]` explicit
  -- cancels the `1 / (2 η s)` term when `y = θ_s` (`a s = 0`).
  have hsuffix_bound : ∀ (s : ℕ) (hs : s ≤ T - 1)
      (y : (Fin s → Ω) → EuclideanSpace ℝ (Fin d)) (hy : ∀ p, y p ∈ Cset),
      ∑ t ∈ Finset.Icc s (T - 1),
          (e t - ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p * F (y p)) ≤
        (∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p *
            ‖sgdTraj Cset η gradVal θ₀ s p - y p‖ ^ 2) / (2 * η s) +
          D ^ 2 * (1 / (2 * η (T - 1)) - 1 / (2 * η s)) +
          (G ^ 2 / 2) * ∑ t ∈ Finset.Icc s (T - 1), η t := by
    intro s hs y hy
    let a : ℕ → ℝ := fun t ↦
      if h : s ≤ t then
        ∑ ω : Fin t → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ t ω *
            ‖sgdTraj Cset η gradVal θ₀ t ω - y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)‖ ^ 2
      else 0
    have ha_eq : ∀ (t : ℕ) (hst : s ≤ t),
        a t = ∑ ω : Fin t → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ t ω *
            ‖sgdTraj Cset η gradVal θ₀ t ω - y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)‖ ^ 2 :=
      fun _ hst ↦ dite_eq_left hst
    have ha_s : a s = ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p *
        ‖sgdTraj Cset η gradVal θ₀ s p - y p‖ ^ 2 := by
      simpa using ha_eq s le_rfl
    have ha_le : ∀ t, s ≤ t → a t ≤ D ^ 2 := fun t hst ↦ by
      rw [ha_eq t hst]
      calc
        ∑ ω : Fin t → Ω,
            sgdPathProb Cset η gradVal stepProb θ₀ t ω *
              ‖sgdTraj Cset η gradVal θ₀ t ω - y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)‖ ^ 2
          ≤ ∑ ω : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t ω * D ^ 2 := by
            refine Finset.sum_le_sum fun ω _ ↦ ?_
            let yω : EuclideanSpace ℝ (Fin d) := y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)
            have hd : ‖sgdTraj Cset η gradVal θ₀ t ω - yω‖ ≤ D :=
              hdiam _ (sgdTraj_mem hclosed hconv η gradVal hθ₀ t ω) yω (hy _)
            have hnn := norm_nonneg (sgdTraj Cset η gradVal θ₀ t ω - yω)
            have hsq : ‖sgdTraj Cset η gradVal θ₀ t ω - yω‖ ^ 2 ≤ D ^ 2 :=
              sq_le_sq' (by linarith [hnn, hD]) hd
            exact mul_le_mul_of_nonneg_left hsq
              (sgdPathProb_nonneg Cset η gradVal hprob θ₀ t ω)
        _ = D ^ 2 := by
            rw [← Finset.sum_mul, sum_sgdPathProb_eq_one Cset η gradVal hprob θ₀ t, one_mul]
    have ha_nn : ∀ t, s ≤ t → 0 ≤ a t := fun t hst ↦ by
      rw [ha_eq t hst]
      exact Finset.sum_nonneg fun ω _ ↦
        mul_nonneg (sgdPathProb_nonneg Cset η gradVal hprob θ₀ t ω) (sq_nonneg _)
    have hstep_t : ∀ t ∈ Finset.Icc s (T - 1),
        e t - ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p * F (y p) ≤
          (a t - a (t + 1)) / (2 * η t) + (G ^ 2 / 2) * η t := by
      intro t ht
      have hst : s ≤ t := (Finset.mem_Icc.mp ht).1
      have hlyap := sgd_one_step_lyapunov hclosed hconv hθ₀ hprob hunb hsec hst
        (hη_pos t).le y hy
      have hat := ha_eq t hst
      have hat1 := ha_eq (t + 1) (by omega)
      have hdiff_F :
          ∑ ω : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t ω *
              (F (sgdTraj Cset η gradVal θ₀ t ω) - F (y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩))) =
            e t - ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p * F (y p) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have htm : t = s + (t - s) := by omega
        have hpref := sum_sgdPathProb_prefix Cset η gradVal hprob θ₀ s (fun p ↦ F (y p)) (t - s)
        have hcast : ∀ (m : ℕ) (hm : s + m = t),
            ∑ ω : Fin t → Ω, sgdPathProb Cset η gradVal stepProb θ₀ t ω *
              F (y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)) =
            ∑ ω : Fin (s + m) → Ω, sgdPathProb Cset η gradVal stepProb θ₀ (s + m) ω *
              F (y (fun i : Fin s ↦ ω ⟨i.1, by omega⟩)) := by
          intro m hm; subst hm; rfl
        rw [hcast (t - s) htm.symm, hpref]
      rw [← hat, ← hat1, hdiff_F] at hlyap
      have h2η : 0 < 2 * η t := by linarith [hη_pos t]
      have hmul : 2 * η t * (e t - ∑ p : Fin s → Ω,
          sgdPathProb Cset η gradVal stepProb θ₀ s p * F (y p)) ≤
          (a t - a (t + 1)) + (η t) ^ 2 * G ^ 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul h2η.le
      rw [mul_div_cancel_left₀ _ h2η.ne', add_div] at hdiv
      have hηsq : (η t) ^ 2 * G ^ 2 / (2 * η t) = (G ^ 2 / 2) * η t := by
        field_simp [(hη_pos t).ne']
      linarith
    have htele :
        ∑ t ∈ Finset.Icc s (T - 1), (a t - a (t + 1)) / (2 * η t) ≤
          a s / (2 * η s) + D ^ 2 * (1 / (2 * η (T - 1)) - 1 / (2 * η s)) := by
      have hη_anti : ∀ t : ℕ, (2 * η t)⁻¹ ≤ (2 * η (t + 1))⁻¹ := fun t ↦ by
        refine inv_anti₀ (by linarith [hη_pos (t + 1)]) ?_
        dsimp [η]
        have hsqrt : Real.sqrt ((t + 1 : ℕ) : ℝ) ≤ Real.sqrt ((t + 2 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : t + 1 ≤ t + 2))
        have hden_pos : 0 < G * Real.sqrt ((t + 1 : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hD.le hden_pos (mul_le_mul_of_nonneg_left hsqrt hG.le))
          (by norm_num)
      have hind : ∀ m : ℕ, s ≤ m →
          ∑ t ∈ Finset.Icc s m, (a t - a (t + 1)) / (2 * η t) ≤
            a s / (2 * η s) + D ^ 2 * (1 / (2 * η m) - 1 / (2 * η s)) -
              a (m + 1) / (2 * η m) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          rw [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_zero, add_zero, sub_div]
        | succ k hk ih =>
          have hIcc : Finset.Icc s (k + 1) = insert (k + 1) (Finset.Icc s k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hgap :
              a (k + 1) / (2 * η (k + 1)) - a (k + 1) / (2 * η k) ≤
                D ^ 2 * (1 / (2 * η (k + 1)) - 1 / (2 * η k)) := by
            have hinv : 0 ≤ (2 * η (k + 1))⁻¹ - (2 * η k)⁻¹ := sub_nonneg.mpr (hη_anti k)
            have hmul := mul_le_mul_of_nonneg_right (ha_le (k + 1) (by omega)) hinv
            simp only [div_eq_mul_inv, one_mul]
            linarith
          have hrew : (a (k + 1) - a (k + 2)) / (2 * η (k + 1)) =
              a (k + 1) / (2 * η (k + 1)) - a (k + 2) / (2 * η (k + 1)) := sub_div _ _ _
          linarith
      have hfinal := hind (T - 1) hs
      have hann : 0 ≤ a (T - 1 + 1) / (2 * η (T - 1)) :=
        div_nonneg (ha_nn (T - 1 + 1) (by omega)) (by linarith [hη_pos (T - 1)])
      linarith
    rw [← ha_s]
    calc
      ∑ t ∈ Finset.Icc s (T - 1),
          (e t - ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p * F (y p))
        ≤ ∑ t ∈ Finset.Icc s (T - 1),
            ((a t - a (t + 1)) / (2 * η t) + (G ^ 2 / 2) * η t) :=
          Finset.sum_le_sum hstep_t
      _ = (∑ t ∈ Finset.Icc s (T - 1), (a t - a (t + 1)) / (2 * η t)) +
            (G ^ 2 / 2) * ∑ t ∈ Finset.Icc s (T - 1), η t := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a s / (2 * η s) + D ^ 2 * (1 / (2 * η (T - 1)) - 1 / (2 * η s)) +
            (G ^ 2 / 2) * ∑ t ∈ Finset.Icc s (T - 1), η t :=
          add_le_add_left htele _
  -- Define suffix averages `S k := (1 / (k + 1)) * ∑ t ∈ Icc (T - 1 - k) (T - 1), e t`.
  let S : ℕ → ℝ := fun k ↦
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - 1 - k) (T - 1), e t
  have hS0 : S 0 = e (T - 1) := by
    simp [S, Finset.Icc_self]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  -- Step 1: Bound `S (T - 1) - F θStar ≤ (3 / 2) * D * G / √T`.
  have hST : S (T - 1) - F θStar ≤ (3 / 2) * D * G / Real.sqrt (T : ℝ) := by
    have h0 := hsuffix_bound 0 (Nat.zero_le _) (fun _ ↦ θStar) (fun _ ↦ hθStar)
    have hconst_sum :
        ∑ t ∈ Finset.Icc 0 (T - 1),
          (e t - ∑ p : Fin 0 → Ω, sgdPathProb Cset η gradVal stepProb θ₀ 0 p * F θStar) =
        (∑ t ∈ Finset.Icc 0 (T - 1), e t) - (T : ℝ) * F θStar := by
      have hcard : #(Finset.Icc 0 (T - 1)) = T := by rw [Nat.card_Icc]; omega
      simp [Finset.sum_sub_distrib, sgdPathProb, Finset.univ_unique, hcard]
    rw [hconst_sum] at h0
    have ha0_le :
        (∑ p : Fin 0 → Ω, sgdPathProb Cset η gradVal stepProb θ₀ 0 p *
            ‖sgdTraj Cset η gradVal θ₀ 0 p - θStar‖ ^ 2) ≤ D ^ 2 := by
      simp only [sgdPathProb, sgdTraj, Finset.univ_unique, Finset.sum_singleton, one_mul]
      exact sq_le_sq' (by linarith [norm_nonneg (θ₀ - θStar), hD]) (hdiam θ₀ hθ₀ θStar hθStar)
    have hη_sum : ∑ t ∈ Finset.Icc 0 (T - 1), η t ≤ 2 * (D / G) * Real.sqrt (T : ℝ) := by
      have hbij : ∑ t ∈ Finset.Icc 0 (T - 1), η t =
          (D / G) * ∑ u ∈ Finset.Icc 1 T, (Real.sqrt (u : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (t : ℕ) _ ↦ t + 1)
          (fun t ht ↦ Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp ht).2; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun u hu ↦ ⟨u - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
            have := (Finset.mem_Icc.mp hu).2; omega⟩, by
            have := (Finset.mem_Icc.mp hu).1; omega⟩)
          (fun t _ ↦ by dsimp [η]; ring)
      rw [hbij]
      have hsq := sum_inv_sqrt_Icc_le le_rfl hT
      simp only [Nat.sub_self, Nat.cast_zero, Real.sqrt_zero, sub_zero] at hsq
      calc
        (D / G) * ∑ u ∈ Finset.Icc 1 T, (Real.sqrt (u : ℝ))⁻¹
          ≤ (D / G) * (2 * Real.sqrt (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (div_nonneg hD.le hG.le)
        _ = 2 * (D / G) * Real.sqrt (T : ℝ) := by ring
    have hη_last : D ^ 2 / (2 * η (T - 1)) = (1 / 2) * D * G * Real.sqrt (T : ℝ) := by
      dsimp [η]
      rw [Nat.sub_add_cancel hT]
      field_simp [hD.ne', hG.ne', hsqrtT_pos.ne']
    have hfirst_le :
        (∑ p : Fin 0 → Ω, sgdPathProb Cset η gradVal stepProb θ₀ 0 p *
            ‖sgdTraj Cset η gradVal θ₀ 0 p - θStar‖ ^ 2) / (2 * η 0) +
          D ^ 2 * (1 / (2 * η (T - 1)) - 1 / (2 * η 0)) ≤
        D ^ 2 / (2 * η (T - 1)) := by
      have h2η0 : 0 ≤ 2 * η 0 := (mul_pos (by norm_num) (hη_pos 0)).le
      have h1 := div_le_div_of_nonneg_right ha0_le h2η0
      have hsub : D ^ 2 * (1 / (2 * η (T - 1)) - 1 / (2 * η 0)) =
          D ^ 2 / (2 * η (T - 1)) - D ^ 2 / (2 * η 0) := by ring
      linarith
    have h2 : (G ^ 2 / 2) * ∑ t ∈ Finset.Icc 0 (T - 1), η t ≤ D * G * Real.sqrt (T : ℝ) := by
      calc
        (G ^ 2 / 2) * ∑ t ∈ Finset.Icc 0 (T - 1), η t
          ≤ (G ^ 2 / 2) * (2 * (D / G) * Real.sqrt (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hη_sum (by positivity)
        _ = D * G * Real.sqrt (T : ℝ) := by field_simp [hG.ne']
    have hsum_le : (∑ t ∈ Finset.Icc 0 (T - 1), e t) - (T : ℝ) * F θStar ≤
        (3 / 2) * D * G * Real.sqrt (T : ℝ) := by linarith
    have hS_rew : S (T - 1) - F θStar =
        ((T : ℝ)⁻¹) * ((∑ t ∈ Finset.Icc 0 (T - 1), e t) - (T : ℝ) * F θStar) := by
      dsimp [S]
      rw [Nat.sub_self, Nat.sub_add_cancel hT, mul_sub, inv_mul_cancel_left₀ hT_pos.ne']
    rw [hS_rew]
    calc
      ((T : ℝ)⁻¹) * ((∑ t ∈ Finset.Icc 0 (T - 1), e t) - (T : ℝ) * F θStar)
        ≤ ((T : ℝ)⁻¹) * ((3 / 2) * D * G * Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hT_pos.le)
      _ = (3 / 2) * D * G / Real.sqrt (T : ℝ) := by
          have hsq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
          field_simp [hT_pos.ne', hsqrtT_pos.ne']
          nlinarith [hsq]
  -- Step 2: Suffix recursion `S (k - 1) - S k ≤ (3 / 2) * D * G / (k * √T)` for `1 ≤ k ≤ T - 1`.
  have hS_step : ∀ k ∈ Finset.Icc 1 (T - 1),
      S (k - 1) - S k ≤ (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * ((k : ℝ)⁻¹) := by
    intro k hk
    obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.mp hk
    set s : ℕ := T - 1 - k
    have hs : s ≤ T - 1 := by omega
    have hrec := hsuffix_bound s hs (fun p ↦ sgdTraj Cset η gradVal θ₀ s p)
      (fun p ↦ sgdTraj_mem hclosed hconv η gradVal hθ₀ s p)
    have hcard_s : #(Finset.Icc s (T - 1)) = k + 1 := by rw [Nat.card_Icc]; omega
    have hlhs_rec :
        ∑ t ∈ Finset.Icc s (T - 1),
          (e t - ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p *
            F (sgdTraj Cset η gradVal θ₀ s p)) =
        (∑ t ∈ Finset.Icc s (T - 1), e t) - ((k + 1 : ℕ) : ℝ) * e s := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard_s, nsmul_eq_mul, e, sgdExpect]
    have has_zero :
        ∑ p : Fin s → Ω, sgdPathProb Cset η gradVal stepProb θ₀ s p *
          ‖sgdTraj Cset η gradVal θ₀ s p - sgdTraj Cset η gradVal θ₀ s p‖ ^ 2 = 0 := by
      simp
    rw [hlhs_rec, has_zero, zero_div, zero_add] at hrec
    -- Evaluate `D^2 * (1 / (2 η (T - 1)) - 1 / (2 η s)) = (1 / 2) * D * G * (√T - √(s + 1))`.
    have hinv_diff :
        D ^ 2 * (1 / (2 * η (T - 1)) - 1 / (2 * η s)) =
          (1 / 2) * D * G * (Real.sqrt (T : ℝ) - Real.sqrt ((s + 1 : ℕ) : ℝ)) := by
      dsimp [η]
      rw [Nat.sub_add_cancel hT]
      have hs1_ne : Real.sqrt ((s + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hD.ne', hG.ne', hsqrtT_pos.ne', hs1_ne]
    -- Bound `(G^2 / 2) * ∑_{t=s}^{T-1} η t ≤ D * G * (√T - √s)`.
    have hη_tail :
        (G ^ 2 / 2) * ∑ t ∈ Finset.Icc s (T - 1), η t ≤
          D * G * (Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)) := by
      have hbij : ∑ t ∈ Finset.Icc s (T - 1), η t =
          (D / G) * ∑ u ∈ Finset.Icc (s + 1) T, (Real.sqrt (u : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (t : ℕ) _ ↦ t + 1)
          (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
            by have := (Finset.mem_Icc.mp ht).2; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun u hu ↦ ⟨u - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hu).1; omega,
            by have := (Finset.mem_Icc.mp hu).2; omega⟩,
            by have := (Finset.mem_Icc.mp hu).1; omega⟩)
          (fun t _ ↦ by dsimp [η]; ring)
      rw [hbij]
      have hsq := sum_inv_sqrt_Icc_le (a := s + 1) (T := T) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hsq
      calc
        (G ^ 2 / 2) * ((D / G) * ∑ u ∈ Finset.Icc (s + 1) T, (Real.sqrt (u : ℝ))⁻¹)
          ≤ (G ^ 2 / 2) * ((D / G) * (2 * (Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (div_nonneg hD.le hG.le))
              (by positivity)
        _ = D * G * (Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)) := by field_simp [hG.ne']
    -- Compare `√T - √(s + 1) ≤ √T - √s = (k + 1) / (√T + √s) ≤ (k + 1) / √T`.
    have hsqrt_le : Real.sqrt (T : ℝ) - Real.sqrt ((s + 1 : ℕ) : ℝ) ≤
        Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ) :=
      sub_le_sub_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ s)) _
    have hsqrt_diff_le : Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) := by
      have hTs : (T : ℝ) - (s : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        have hnat : T - s = k + 1 := by omega
        rw [← Nat.cast_sub (by omega : s ≤ T), hnat]
      have hsum_pos : 0 < Real.sqrt (T : ℝ) + Real.sqrt (s : ℝ) := by
        linarith [Real.sqrt_nonneg (s : ℝ)]
      have hmul_id :
          (Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)) * (Real.sqrt (T : ℝ) + Real.sqrt (s : ℝ)) =
            ((k + 1 : ℕ) : ℝ) := by
        have h1 : (Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)) *
            (Real.sqrt (T : ℝ) + Real.sqrt (s : ℝ)) =
            Real.sqrt (T : ℝ) ^ 2 - Real.sqrt (s : ℝ) ^ 2 := by ring
        rw [h1, Real.sq_sqrt hT_pos.le, Real.sq_sqrt (Nat.cast_nonneg _), hTs]
      have hTle : Real.sqrt (T : ℝ) ≤ Real.sqrt (T : ℝ) + Real.sqrt (s : ℝ) := by
        linarith [Real.sqrt_nonneg (s : ℝ)]
      calc
        Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)
          = ((k + 1 : ℕ) : ℝ) / (Real.sqrt (T : ℝ) + Real.sqrt (s : ℝ)) := by
            field_simp [hsum_pos.ne']; linarith [hmul_id]
        _ ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqrtT_pos hTle
    -- Algebraic identity for `S (k - 1) - S k`.
    have hIcc_split : Finset.Icc s (T - 1) = insert s (Finset.Icc (T - 1 - (k - 1)) (T - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs_notmem : s ∉ Finset.Icc (T - 1 - (k - 1)) (T - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hsum_split :
        ∑ t ∈ Finset.Icc s (T - 1), e t =
          e s + ∑ t ∈ Finset.Icc (T - 1 - (k - 1)) (T - 1), e t := by
      rw [hIcc_split, Finset.sum_insert hs_notmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hS_diff :
        S (k - 1) - S k =
          (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
            ((∑ t ∈ Finset.Icc s (T - 1), e t) - ((k + 1 : ℕ) : ℝ) * e s) := by
      dsimp [S]
      rw [Nat.sub_add_cancel hk1, hsum_split]
      push_cast
      field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
      ring
    have hrhs_le :
        (∑ t ∈ Finset.Icc s (T - 1), e t) - ((k + 1 : ℕ) : ℝ) * e s ≤
          (3 / 2) * D * G * (((k + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ)) := by
      have hDG_pos : 0 < D * G := mul_pos hD hG
      have h1 : (1 / 2) * D * G * (Real.sqrt (T : ℝ) - Real.sqrt ((s + 1 : ℕ) : ℝ)) ≤
          (1 / 2) * D * G * (((k + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsqrt_le.trans hsqrt_diff_le) (by positivity)
      have h2 : D * G * (Real.sqrt (T : ℝ) - Real.sqrt (s : ℝ)) ≤
          D * G * (((k + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_diff_le hDG_pos.le
      linarith [hrec, hinv_diff, hη_tail]
    rw [hS_diff]
    calc
      (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
          ((∑ t ∈ Finset.Icc s (T - 1), e t) - ((k + 1 : ℕ) : ℝ) * e s)
        ≤ (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
            ((3 / 2) * D * G * (((k + 1 : ℕ) : ℝ) / Real.sqrt (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hrhs_le (by positivity)
      _ = (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * ((k : ℝ)⁻¹) := by
          field_simp [hk_pos.ne', hk1_pos.ne', hsqrtT_pos.ne']
  -- Step 3: Telescope `S 0 - S (T - 1) = ∑ k ∈ Icc 1 (T - 1), (S (k - 1) - S k)`.
  have hS_tele : S 0 - S (T - 1) = ∑ k ∈ Finset.Icc 1 (T - 1), (S (k - 1) - S k) := by
    have hind : ∀ m : ℕ, S 0 - S m = ∑ k ∈ Finset.Icc 1 m, (S (k - 1) - S k) := fun m ↦ by
      induction m with
      | zero => simp
      | succ j ih =>
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, ← ih]
        ring
    exact hind (T - 1)
  have hsum_k :
      ∑ k ∈ Finset.Icc 1 (T - 1), (S (k - 1) - S k) ≤
        (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * (1 + Real.log (T : ℝ)) := by
    rcases eq_or_lt_of_le hT with rfl | hT2
    · have hempty : Finset.Icc 1 (1 - 1) = ∅ := by ext k; simp
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ Real.log (1 : ℝ) := Real.log_nonneg le_rfl
      positivity
    · have hTm1 : 1 ≤ T - 1 := by omega
      have hlog_mono : Real.log ((T - 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hTm1) (by exact_mod_cast Nat.sub_le T 1)
      have hharm : ∑ k ∈ Finset.Icc 1 (T - 1), ((k : ℝ)⁻¹) ≤ 1 + Real.log (T : ℝ) :=
        (sum_inv_Icc_le_one_add_log hTm1).trans (by linarith)
      calc
        ∑ k ∈ Finset.Icc 1 (T - 1), (S (k - 1) - S k)
          ≤ ∑ k ∈ Finset.Icc 1 (T - 1), (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * ((k : ℝ)⁻¹) :=
            Finset.sum_le_sum hS_step
        _ = (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * ∑ k ∈ Finset.Icc 1 (T - 1), ((k : ℝ)⁻¹) := by
            rw [← Finset.mul_sum]
        _ ≤ (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
  -- Combine `e (T - 1) - F θStar = (S 0 - S (T - 1)) + (S (T - 1) - F θStar)`
  -- `≤ (D G / √T) * (3 + (3 / 2) * log T) ≤ 2 D G * (2 + log T) / √T`.
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  have hcomb : e (T - 1) - F θStar ≤
      (3 + (3 / 2) * Real.log (T : ℝ)) * (D * G / Real.sqrt (T : ℝ)) := by
    have h1 : e (T - 1) - F θStar = (S 0 - S (T - 1)) + (S (T - 1) - F θStar) := by
      rw [hS0]; ring
    have hrhs_eq :
        (3 / 2) * (D * G / Real.sqrt (T : ℝ)) * (1 + Real.log (T : ℝ)) +
          (3 / 2) * D * G / Real.sqrt (T : ℝ) =
        (3 + (3 / 2) * Real.log (T : ℝ)) * (D * G / Real.sqrt (T : ℝ)) := by ring
    linarith [h1, hS_tele, hsum_k, hST, hrhs_eq]
  exact hcomb

/-- Last-iterate projected stochastic subgradient descent convergence bound: for a closed convex
set $\mathcal{C}$ of diameter at most $D > 0$, a function $F$ with unbiased stochastic subgradient
oracle having conditional second moment $\mathbb{E}\|\mathbf{g}_t\|_2^2 \le G^2$ ($G > 0$), and
polynomial step size $\eta_t = \frac{D}{G \sqrt{t + 1}}$ ($0 \le t < T$, matching 1-based
$\frac{D}{G \sqrt{t}}$ on $t \in \{1, \dots, T\}$), the $T$-step iterate $\theta_T$ (`1 ≤ T`)
satisfies
$$\mathbb{E}[F(\theta_T)] - F(\theta^*) \le 2 D G \frac{2 + \log T}{\sqrt{T}}.$$ -/
theorem stochastic_proj_subgrad_last_iterate_le {d : ℕ} {Ω : Type*} [Fintype Ω]
    {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Cset) (hconv : Convex ℝ Cset)
    {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (hdiam : ∀ x ∈ Cset, ∀ y ∈ Cset, ‖x - y‖ ≤ D)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradVal : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {stepProb : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Cset) (hθStar : θStar ∈ Cset)
    (hprob : ∀ t θ, IsProbDist (stepProb t θ))
    (hunb : ∀ t, ∀ θ ∈ Cset,
      ∃ g ∈ subdiffOn Cset F θ,
        ∀ j : Fin d, ∑ ω : Ω, stepProb t θ ω * (gradVal t θ ω).ofLp j = g.ofLp j)
    (hsec : ∀ t, ∀ θ ∈ Cset, ∑ ω : Ω, stepProb t θ ω * ‖gradVal t θ ω‖ ^ 2 ≤ G ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    let η : ℕ → ℝ := fun t ↦ D / (G * Real.sqrt ((t + 1 : ℕ) : ℝ))
    sgdExpect Cset η gradVal stepProb θ₀ T F - F θStar ≤
      2 * D * G * ((2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
  intro η
  have hpred := sgdExpect_pred_sub_le hclosed hconv hD hG hdiam hθ₀ hθStar hprob hunb hsec
    (T := T + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hpred
  refine hpred.trans ?_
  have hDG_pos : 0 < D * G := mul_pos hD hG
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp only [Nat.cast_one, Real.log_one, add_zero, Real.sqrt_one, div_one,
      Nat.reduceAdd, Nat.cast_ofNat]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hsqrt2_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_ge1 : (9 / 8 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 8)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hfrac : (3 + (3 / 2) * Real.log (2 : ℝ)) / Real.sqrt (2 : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hsqrt2_pos]
      linarith
    calc
      (3 + (3 / 2) * Real.log (2 : ℝ)) * (D * G / Real.sqrt (2 : ℝ))
        = (D * G) * ((3 + (3 / 2) * Real.log (2 : ℝ)) / Real.sqrt (2 : ℝ)) := by ring
      _ ≤ (D * G) * 4 := mul_le_mul_of_nonneg_left hfrac hDG_pos.le
      _ = 2 * D * G * 2 := by ring
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hT2_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hTp1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
    have hlog_diff : Real.log ((T + 1 : ℕ) : ℝ) - Real.log (T : ℝ) ≤ 1 / 2 := by
      rw [← Real.log_div hTp1_pos.ne' hT_pos.ne']
      have hdiv_pos : 0 < ((T + 1 : ℕ) : ℝ) / (T : ℝ) := div_pos hTp1_pos hT_pos
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have hsub : ((T + 1 : ℕ) : ℝ) / (T : ℝ) - 1 = 1 / (T : ℝ) := by
        push_cast; field_simp [hT_pos.ne']; ring
      have hinv : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT2_real
      linarith
    have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
    have hnum_le : 3 + (3 / 2) * Real.log ((T + 1 : ℕ) : ℝ) ≤ 2 * (2 + Real.log (T : ℝ)) := by
      linarith
    have hsqrt_le : Real.sqrt (T : ℝ) ≤ Real.sqrt ((T + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hdiv_le :
        (3 + (3 / 2) * Real.log ((T + 1 : ℕ) : ℝ)) / Real.sqrt ((T + 1 : ℕ) : ℝ) ≤
          (2 * (2 + Real.log (T : ℝ))) / Real.sqrt (T : ℝ) := by
      calc
        (3 + (3 / 2) * Real.log ((T + 1 : ℕ) : ℝ)) / Real.sqrt ((T + 1 : ℕ) : ℝ)
          ≤ (2 * (2 + Real.log (T : ℝ))) / Real.sqrt ((T + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
        _ ≤ (2 * (2 + Real.log (T : ℝ))) / Real.sqrt (T : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqrtT_pos hsqrt_le
    calc
      (3 + (3 / 2) * Real.log ((T + 1 : ℕ) : ℝ)) * (D * G / Real.sqrt ((T + 1 : ℕ) : ℝ))
        = (D * G) * ((3 + (3 / 2) * Real.log ((T + 1 : ℕ) : ℝ)) /
            Real.sqrt ((T + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (D * G) * ((2 * (2 + Real.log (T : ℝ))) / Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hDG_pos.le
      _ = 2 * D * G * ((2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by ring

end ShamirZhangSgd

/-! ### 2. $T$-Round Adaptive Composition and CLDP-SGD Privacy-Convergence -/

section IteratedPrivacyAndMainTheorem

/-- $T$-round adaptive composition of subsampled shuffle mechanisms: at round `t` (given transcript
history `y : Fin t → histogramSet B k`), each client `i` maps its datum `D i` via the
round-adapted map `clientMap t y (D i)` before applying the $\varepsilon_0$-LDP kernel `R` and the
$(n, k)$-subsampled shuffler. -/
noncomputable def iteratedSubsampledShuffleMech {X U : Type*} {B : ℕ}
    (n k : ℕ) (R : U → Fin B → ℝ)
    (clientMap : (t : ℕ) → (Fin t → histogramSet B k) → X → U) :
    (T : ℕ) → (Fin n → X) → (Fin T → histogramSet B k) → ℝ
  | 0, _, _ => 1
  | T + 1, D, tr =>
    let prev : Fin T → histogramSet B k := fun i ↦ tr i.castSucc
    iteratedSubsampledShuffleMech n k R clientMap T D prev *
      subsampledShuffleMech n k (fun x ↦ R (clientMap T prev x)) D (tr (Fin.last T))

/-- Unfolding formula for `iteratedSubsampledShuffleMech` at `0`. -/
@[simp]
lemma iteratedSubsampledShuffleMech_zero {X U : Type*} {B : ℕ}
    (n k : ℕ) (R : U → Fin B → ℝ)
    (clientMap : (t : ℕ) → (Fin t → histogramSet B k) → X → U)
    (D : Fin n → X) (tr : Fin 0 → histogramSet B k) :
    iteratedSubsampledShuffleMech n k R clientMap 0 D tr = 1 :=
  rfl

/-- Unfolding formula for `iteratedSubsampledShuffleMech` at `T + 1`. -/
lemma iteratedSubsampledShuffleMech_succ {X U : Type*} {B : ℕ}
    (n k : ℕ) (R : U → Fin B → ℝ)
    (clientMap : (t : ℕ) → (Fin t → histogramSet B k) → X → U)
    (T : ℕ) (D : Fin n → X) (tr : Fin (T + 1) → histogramSet B k) :
    iteratedSubsampledShuffleMech n k R clientMap (T + 1) D tr =
      iteratedSubsampledShuffleMech n k R clientMap T D (fun i ↦ tr i.castSucc) *
        subsampledShuffleMech n k (fun x ↦ R (clientMap T (fun i ↦ tr i.castSucc) x)) D
          (tr (Fin.last T)) :=
  rfl

/-- `iteratedSubsampledShuffleMech` is a discrete Markov kernel for every horizon `T`. -/
lemma isDiscreteMarkovKernel_iteratedSubsampledShuffleMech {X U : Type*} {B n k : ℕ}
    (hkn : k ≤ n) {R : U → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R)
    (clientMap : (t : ℕ) → (Fin t → histogramSet B k) → X → U) :
    ∀ T : ℕ, IsDiscreteMarkovKernel (iteratedSubsampledShuffleMech n k R clientMap T)
  | 0 => by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩
  | T + 1 => by
    have hprev := isDiscreteMarkovKernel_iteratedSubsampledShuffleMech hkn hR clientMap T
    have hstep : ∀ prev : Fin T → histogramSet B k,
        IsDiscreteMarkovKernel
          (subsampledShuffleMech n k (fun x ↦ R (clientMap T prev x))) := fun prev ↦ by
      refine isDiscreteMarkovKernel_subsampledShuffleMech hkn ?_
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      exact ⟨fun x b ↦ hR.nonneg _ b, fun x ↦ hR.sum_eq_one _⟩
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun D tr ↦ mul_nonneg (hprev.nonneg D _) ((hstep _).nonneg D _), fun D ↦ ?_⟩
    let e : (Fin (T + 1) → histogramSet B k) ≃
        (Fin T → histogramSet B k) × histogramSet B k :=
      { toFun := fun tr ↦ (fun i ↦ tr i.castSucc, tr (Fin.last T))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun tr ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨prev, last⟩ ↦ Prod.ext (by ext j; simp) (by simp) }
    have heq := Fintype.sum_equiv e (fun tr : Fin (T + 1) → histogramSet B k ↦
        iteratedSubsampledShuffleMech n k R clientMap (T + 1) D tr)
      (fun p ↦ iteratedSubsampledShuffleMech n k R clientMap T D p.1 *
        subsampledShuffleMech n k (fun x ↦ R (clientMap T p.1 x)) D p.2) (fun _ ↦ rfl)
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hstep _).sum_eq_one, mul_one]
    exact hprev.sum_eq_one D

/-- $T$-round adaptive RDP composition: if `R` is $\varepsilon_0$-LDP, then for every integer
$\lambda \ge 2$, the $T$-round adaptive subsampled shuffle mechanism satisfies
$(\lambda, T \cdot \mathrm{generalUpperBound}(n, k, \varepsilon_0, \lambda))$-RDP. -/
theorem isRenyiDP_iteratedSubsampledShuffleMech {X U : Type*} {B n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {R : U → Fin B → ℝ} (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    (clientMap : (t : ℕ) → (Fin t → histogramSet B k) → X → U)
    {lam : ℕ} (hlam : 2 ≤ lam) :
    ∀ T : ℕ,
      isRenyiDP (isDiscreteMarkovKernel_iteratedSubsampledShuffleMech hkn hR clientMap T)
        (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam)
  | 0 => by
    have hlam_gt1 : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 1 < lam)
    rw [Nat.cast_zero, zero_mul, isRenyiDP_iff_sum_pow_le _ hlam_gt1]
    intro D D' _
    refine ⟨fun _ h0 ↦ by simp at h0, ?_⟩
    simp
  | T + 1 => by
    have hlam_gt1 : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 1 < lam)
    have ih := isRenyiDP_iteratedSubsampledShuffleMech hk hkn hε₀ hR hLDP clientMap hlam T
    have hR_prev : ∀ prev : Fin T → histogramSet B k,
        IsDiscreteMarkovKernel (fun x : X ↦ R (clientMap T prev x)) := fun prev ↦ by
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      exact ⟨fun x b ↦ hR.nonneg _ b, fun x ↦ hR.sum_eq_one _⟩
    have hstep_rdp : ∀ prev : Fin T → histogramSet B k,
        isRenyiDP (isDiscreteMarkovKernel_subsampledShuffleMech hkn (hR_prev prev))
          (lam : ℝ) (generalUpperBound n k ε₀ lam) := fun prev ↦ by
      refine isRenyiDP_subsampledShuffleMech hk hkn hε₀ (hR_prev prev) ?_ lam hlam
      rw [isLocalDP_iff_pointwise]
      intro x₁ x₂ b
      exact isLocalDP_pointwise hLDP (clientMap T prev x₁) (clientMap T prev x₂) b
    have hcomp := isRenyiDP_seqCompMech
      (isDiscreteMarkovKernel_iteratedSubsampledShuffleMech hkn hR clientMap T)
      (fun prev ↦ isDiscreteMarkovKernel_subsampledShuffleMech hkn (hR_prev prev))
      hlam_gt1 ih hstep_rdp
    -- Transfer RDP across the bijection `Fin (T + 1) → histogramSet B k ≃ (Fin T → ...) × ...`.
    have heps_eq : ((T + 1 : ℕ) : ℝ) * generalUpperBound n k ε₀ lam =
        (T : ℝ) * generalUpperBound n k ε₀ lam + generalUpperBound n k ε₀ lam := by
      push_cast; ring
    rw [heps_eq, isRenyiDP_iff_sum_pow_le _ hlam_gt1]
    rw [isRenyiDP_iff_sum_pow_le _ hlam_gt1] at hcomp
    intro D D' hAdj
    obtain ⟨hdom, hsum⟩ := hcomp hAdj
    let e : (Fin (T + 1) → histogramSet B k) ≃
        (Fin T → histogramSet B k) × histogramSet B k :=
      { toFun := fun tr ↦ (fun i ↦ tr i.castSucc, tr (Fin.last T))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun tr ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨prev, last⟩ ↦ Prod.ext (by ext j; simp) (by simp) }
    have hval : ∀ (E : Fin n → X) (tr : Fin (T + 1) → histogramSet B k),
        iteratedSubsampledShuffleMech n k R clientMap (T + 1) E tr =
          seqCompMech (iteratedSubsampledShuffleMech n k R clientMap T)
            (fun E' prev ↦ subsampledShuffleMech n k (fun x ↦ R (clientMap T prev x)) E')
            E (e tr) := fun _ _ ↦ rfl
    refine ⟨fun tr h0 ↦ ?_, ?_⟩
    · rw [hval] at h0 ⊢
      exact hdom (e tr) h0
    · have hbij :
          ∑ tr ∈ Finset.univ.filter
              (fun tr ↦ 0 < iteratedSubsampledShuffleMech n k R clientMap (T + 1) D' tr),
            iteratedSubsampledShuffleMech n k R clientMap (T + 1) D tr ^ (lam : ℝ) *
              iteratedSubsampledShuffleMech n k R clientMap (T + 1) D' tr ^ (1 - (lam : ℝ)) =
          ∑ p ∈ Finset.univ.filter
              (fun p ↦ 0 < seqCompMech (iteratedSubsampledShuffleMech n k R clientMap T)
                (fun E' prev ↦ subsampledShuffleMech n k (fun x ↦ R (clientMap T prev x)) E')
                D' p),
            seqCompMech (iteratedSubsampledShuffleMech n k R clientMap T)
              (fun E' prev ↦ subsampledShuffleMech n k (fun x ↦ R (clientMap T prev x)) E') D p ^
                (lam : ℝ) *
              seqCompMech (iteratedSubsampledShuffleMech n k R clientMap T)
                (fun E' prev ↦ subsampledShuffleMech n k (fun x ↦ R (clientMap T prev x)) E')
                D' p ^ (1 - (lam : ℝ)) := by
        refine Finset.sum_bij (fun tr _ ↦ e tr)
          (fun tr htr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htr ⊢
            rwa [← hval])
          (fun _ _ _ _ h ↦ e.injective h)
          (fun p hp ↦ ⟨e.symm p, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            simpa [hval] using hp, e.apply_symm_apply p⟩)
          (fun tr _ ↦ by simp [hval])
      rw [hbij]
      exact hsum

/-- Exact transcript-law bridge: when each client maps its datum `x` via
`clientMap t tr x = stateClientMap t (sgdTraj Cset η gradVal θ₀ t tr) x`, the trajectory probability
`sgdPathProb` under step kernel `stepProb t θ = subsampledShuffleMech n k R (fun i ↦
stateClientMap t θ (D_data i))` is identically equal to the `T`-round adaptive mechanism probability
`iteratedSubsampledShuffleMech n k R clientMap T D_data`. -/
theorem sgdPathProb_eq_iteratedSubsampledShuffleMech {X U : Type*} {d B n k : ℕ}
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ)
    (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → histogramSet B k → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d))
    (R : U → Fin B → ℝ)
    (stateClientMap : ℕ → EuclideanSpace ℝ (Fin d) → X → U)
    (D_data : Fin n → X) :
    ∀ (t : ℕ) (tr : Fin t → histogramSet B k),
      sgdPathProb Cset η gradVal
        (fun s θ ↦ subsampledShuffleMech n k R (fun i ↦ stateClientMap s θ (D_data i)))
        θ₀ t tr =
      iteratedSubsampledShuffleMech n k R
        (fun s prev x ↦ stateClientMap s (sgdTraj Cset η gradVal θ₀ s prev) x)
        t D_data tr
  | 0, _ => rfl
  | t + 1, tr => by
    let prev : Fin t → histogramSet B k := fun i ↦ tr i.castSucc
    let θt := sgdTraj Cset η gradVal θ₀ t prev
    have ih := sgdPathProb_eq_iteratedSubsampledShuffleMech Cset η gradVal θ₀ R stateClientMap
      D_data t prev
    have hstep :
        subsampledShuffleMech n k R (fun i ↦ stateClientMap t θt (D_data i)) (tr (Fin.last t)) =
          subsampledShuffleMech n k (fun x ↦ R (stateClientMap t θt x)) D_data
            (tr (Fin.last t)) := by
      simp only [subsampledShuffleMech_def, shuffleMech_eq_prodShuffleDist, prodShuffleDist_def]
    simpa [sgdPathProb, iteratedSubsampledShuffleMech_succ, prev, θt, hstep] using
      congrArg (· * subsampledShuffleMech n k (fun x ↦ R (stateClientMap t θt x)) D_data
        (tr (Fin.last t))) ih

/-- Exact pushforward expectation bridge: `sgdExpect` at horizon `T` equals the expectation of
`φ (sgdTraj Cset η gradVal θ₀ T tr)` under `iteratedSubsampledShuffleMech`. -/
theorem sgdExpect_eq_sum_iteratedSubsampledShuffleMech {X U : Type*} {d B n k : ℕ}
    (Cset : Set (EuclideanSpace ℝ (Fin d)))
    (η : ℕ → ℝ)
    (gradVal : ℕ → EuclideanSpace ℝ (Fin d) → histogramSet B k → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d))
    (R : U → Fin B → ℝ)
    (stateClientMap : ℕ → EuclideanSpace ℝ (Fin d) → X → U)
    (D_data : Fin n → X) (T : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    sgdExpect Cset η gradVal
      (fun s θ ↦ subsampledShuffleMech n k R (fun i ↦ stateClientMap s θ (D_data i)))
      θ₀ T φ =
    ∑ tr : Fin T → histogramSet B k,
      iteratedSubsampledShuffleMech n k R
        (fun s prev x ↦ stateClientMap s (sgdTraj Cset η gradVal θ₀ s prev) x)
        T D_data tr * φ (sgdTraj Cset η gradVal θ₀ T tr) := by
  unfold sgdExpect
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [sgdPathProb_eq_iteratedSubsampledShuffleMech]

/-- Optimal $(\varepsilon, \delta)$-DP parameter over integer RDP orders $\lambda \ge 2$ for
$T$-round CLDP-SGD. -/
noncomputable def cldpSgdOptimalEps (n k T : ℕ) (ε₀ delta : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ lam : ℕ, 2 ≤ lam ∧
    r = rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta}

/-- Because integer orders $\lambda \ge 2$ satisfy $\lambda - 1 \ge 1$, the set of candidate
$(\varepsilon, \delta)$-DP parameters in `cldpSgdOptimalEps n k T ε₀ delta` is bounded below for
every `0 ≤ ε₀` and `delta : ℝ`. -/
lemma bddBelow_cldpSgdOptimalEps (n k T : ℕ) {ε₀ delta : ℝ} (hε₀ : 0 ≤ ε₀) :
    BddBelow {r : ℝ | ∃ lam : ℕ, 2 ≤ lam ∧
      r = rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta} := by
  refine ⟨min (Real.log (1 / delta)) 0 + Real.log (1 / 2) - 1, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  have hlam2 : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam1_ge1 : (1 : ℝ) ≤ (lam : ℝ) - 1 := by linarith
  have hlam1_pos : (0 : ℝ) < (lam : ℝ) - 1 := by linarith
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hgb_nn : 0 ≤ (T : ℝ) * generalUpperBound n k ε₀ lam :=
    mul_nonneg (Nat.cast_nonneg T) (generalUpperBound_nonneg n k hε₀ hlam)
  have ht1 : min (Real.log (1 / delta)) 0 ≤ Real.log (1 / delta) / ((lam : ℝ) - 1) := by
    rcases le_or_gt 0 (Real.log (1 / delta)) with hlog_nn | hlog_neg
    · rw [min_eq_right hlog_nn]
      exact div_nonneg hlog_nn hlam1_pos.le
    · rw [min_eq_left hlog_neg.le, le_div_iff₀ hlam1_pos]
      nlinarith
  have ht2 : Real.log (1 / 2) ≤ Real.log (1 - 1 / (lam : ℝ)) := by
    refine Real.log_le_log (by norm_num) ?_
    have hinv : 1 / (lam : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlam2
    linarith
  have ht3 : Real.log (lam : ℝ) / ((lam : ℝ) - 1) ≤ 1 := by
    rw [div_le_iff₀ hlam1_pos]
    have hlog := Real.log_le_sub_one_of_pos hlam_pos
    linarith
  rw [rdpToDpEps_def]
  have hsplit :
      (Real.log (1 / delta) + ((lam : ℝ) - 1) * Real.log (1 - 1 / (lam : ℝ)) -
          Real.log (lam : ℝ)) / ((lam : ℝ) - 1) =
        Real.log (1 / delta) / ((lam : ℝ) - 1) + Real.log (1 - 1 / (lam : ℝ)) -
          Real.log (lam : ℝ) / ((lam : ℝ) - 1) := by
    field_simp [hlam1_pos.ne']
  rw [hsplit]
  linarith

/-- For any `0 ≤ ε₀`, `delta : ℝ`, and integer order `2 ≤ lam`, `cldpSgdOptimalEps n k T ε₀ delta`
is at most the order-`lam` conversion bound
`rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta`. -/
lemma cldpSgdOptimalEps_le (n k T : ℕ) {ε₀ delta : ℝ} (hε₀ : 0 ≤ ε₀)
    {lam : ℕ} (hlam : 2 ≤ lam) :
    cldpSgdOptimalEps n k T ε₀ delta ≤
      rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta :=
  csInf_le (bddBelow_cldpSgdOptimalEps n k T hε₀) ⟨lam, hlam, rfl⟩

/-- Combined privacy-convergence guarantees of $T$-round CLDP-SGD:
Let $\mathcal{C} \subset \mathbb{R}^d$ be nonempty, closed, and convex with diameter at most
$D > 0$; let $f(\cdot, x) : \mathbb{R}^d \to \mathbb{R}$ be convex and $L$-Lipschitz ($L > 0$)
with respect to the dual $\ell_g$-norm ($1/p + 1/g = 1$) with subgradient oracle
`gradMap θ x ∈ hilbertSubdiff (fun z ↦ f z x) θ`; and let $\mathcal{R}_p$ be an unbiased
bounded-variance $\varepsilon_0$-LDP local randomizer on $\mathcal{B}_p^d(L)$ with variance bound
$G_p^2(L)$. Running CLDP-SGD with clipping threshold $C = L$, subsampling size $1 \le k \le n$
($\gamma = k / n$), and step size $\eta_t = \frac{D}{G\sqrt{t+1}}$ ($0 \le t < T$, with
$G = \sqrt{\max\{d^{1 - 2/p}, 1\} L^2 + G_p^2(L)/(\gamma n)}$) over $T \ge 1$ rounds yields:
1. **Privacy**: the $T$-round adaptive transcript mechanism is $(\varepsilon, \delta)$-DP for
   every $\delta > 0$ and every $\varepsilon = \mathrm{rdpToDpEps}(\lambda, T\,\varepsilon(\lambda),
   \delta)$ with integer $\lambda \ge 2$, and also at the infimum `cldpSgdOptimalEps n k T ε₀ δ`.
2. **Convergence**: for every dataset `D_data` and reference point $\theta^* \in \mathcal{C}$, the
   expectation of the empirical risk $F(\theta_T, \mathcal{D})$ at the $T$-step iterate $\theta_T$
   under the $T$-round transcript mechanism equals `sgdExpect ... T (ermObj f D_data)` and
   satisfies
   $$\mathbb{E}[F(\theta_T, \mathcal{D})] - F(\theta^*, \mathcal{D}) \le
   2 D G \frac{2 + \log T}{\sqrt{T}}.$$ -/
theorem cldpSgd_privacy_and_convergence {X : Type*} {d B n k T : ℕ} {p g : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : 1 ≤ g) (hdual : p⁻¹ + g⁻¹ = 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hT : 1 ≤ T)
    {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed Cset) (hconv : Convex ℝ Cset)
    {D L ε₀ : ℝ} (hD : 0 < D) (hL : 0 < L) (hε₀ : 0 ≤ ε₀)
    (hdiam : ∀ x ∈ Cset, ∀ y ∈ Cset, ‖x - y‖ ≤ D)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hLip : ∀ (x : X) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)),
      |f θ₁ x - f θ₂ x| ≤ L * ‖(WithLp.toLp g (θ₁.ofLp - θ₂.ofLp) : WithLp g (Fin d → ℝ))‖)
    (gradMap : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ (θ : EuclideanSpace ℝ (Fin d)) (x : X),
      gradMap θ x ∈ hilbertSubdiff (fun z ↦ f z x) θ)
    {R : WithLp p (Fin d → ℝ) → Fin B → ℝ}
    {decode : Fin B → EuclideanSpace ℝ (Fin d)} {GpSq : ℝ → ℝ}
    (hLdp : IsUnbiasedBoundedVarLdp p L ε₀ R decode GpSq)
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ Cset) :
    let γ : ℝ := (k : ℝ) / (n : ℝ)
    let G : ℝ := Real.sqrt (lpToL2Factor d p * L ^ 2 + GpSq L / (γ * (n : ℝ)))
    let η : ℕ → ℝ := fun t ↦ D / (G * Real.sqrt ((t + 1 : ℕ) : ℝ))
    let gradVal : ℕ → EuclideanSpace ℝ (Fin d) → histogramSet B k → EuclideanSpace ℝ (Fin d) :=
      fun _ _ h ↦ decodeHistogramAvg decode h
    let clientMap : (t : ℕ) → (Fin t → histogramSet B k) → X → WithLp p (Fin d → ℝ) :=
      fun t tr x ↦
        cldpClip L (WithLp.toLp p (gradMap (sgdTraj Cset η gradVal θ₀ t tr) x).ofLp)
    -- Part 1: Privacy of the `T`-round CLDP-SGD transcript mechanism
    (∀ delta : ℝ, 0 < delta →
      (∀ lam : ℕ, 2 ≤ lam →
        isCentralDP (iteratedSubsampledShuffleMech n k R clientMap T)
          (rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta) delta) ∧
      isCentralDP (iteratedSubsampledShuffleMech n k R clientMap T)
        (cldpSgdOptimalEps n k T ε₀ delta) delta) ∧
    -- Part 2: `T`-step last-iterate convergence of CLDP-SGD and exact transcript-expectation bridge
    (∀ (D_data : Fin n → X) (θStar : EuclideanSpace ℝ (Fin d)), θStar ∈ Cset →
      let stepProb : ℕ → EuclideanSpace ℝ (Fin d) → histogramSet B k → ℝ :=
        fun _ θ ↦ subsampledShuffleMech n k R
          (fun i ↦ cldpClip L (WithLp.toLp p (gradMap θ (D_data i)).ofLp))
      sgdExpect Cset η gradVal stepProb θ₀ T (ermObj f D_data) =
        (∑ tr : Fin T → histogramSet B k,
          iteratedSubsampledShuffleMech n k R clientMap T D_data tr *
            ermObj f D_data (sgdTraj Cset η gradVal θ₀ T tr)) ∧
      sgdExpect Cset η gradVal stepProb θ₀ T (ermObj f D_data) -
          ermObj f D_data θStar ≤
        2 * D * G * ((2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ))) := by
  intro γ G η gradVal clientMap
  have hR : IsDiscreteMarkovKernel R := hLdp.1
  have hR_ldp : isLocalDP R ε₀ := hLdp.2.1
  have hGpSq_nn : 0 ≤ GpSq L := by
    have h0_mem : (0 : WithLp p (Fin d → ℝ)) ∈ lpBall d p L := by
      have : Fact (1 ≤ p) := ⟨hp⟩
      rw [mem_lpBall_iff, norm_zero]
      exact hL.le
    refine le_trans ?_ (hLdp.2.2.2 0 h0_mem)
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hR.nonneg 0 y) (sq_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hγn : γ * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
  have hG_sq_pos : 0 < lpToL2Factor d p * L ^ 2 + GpSq L / (γ * (n : ℝ)) := by
    have h1 : 0 < lpToL2Factor d p * L ^ 2 := mul_pos (lpToL2Factor_pos d p) (sq_pos_of_pos hL)
    have h2 : 0 ≤ GpSq L / (γ * (n : ℝ)) := by rw [hγn]; exact div_nonneg hGpSq_nn hk_pos.le
    linarith
  have hG_pos : 0 < G := Real.sqrt_pos.mpr hG_sq_pos
  have hG_sq : G ^ 2 = lpToL2Factor d p * L ^ 2 + GpSq L / (γ * (n : ℝ)) :=
    Real.sq_sqrt hG_sq_pos.le
  refine ⟨fun delta hdelta ↦ ?_, fun D_data θStar hθStar ↦ ?_⟩
  · -- Part 1: Privacy via composition and RDP-to-DP conversion.
    have hM := isDiscreteMarkovKernel_iteratedSubsampledShuffleMech hkn hR clientMap T
    have hdp_at : ∀ lam : ℕ, 2 ≤ lam →
        isCentralDP (iteratedSubsampledShuffleMech n k R clientMap T)
          (rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta) delta := by
      intro lam hlam
      have hrdp := isRenyiDP_iteratedSubsampledShuffleMech hk hkn hε₀ hR hR_ldp clientMap hlam T
      have hlam_gt1 : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 1 < lam)
      exact isCentralDP_of_isRenyiDP_at hM hlam_gt1 hdelta hrdp
    refine ⟨hdp_at, ?_⟩
    -- Infimum over integer `lam ≥ 2` preserves `isCentralDP` and is `BddBelow` for all `delta > 0`.
    rw [isCentralDP_iff]
    intro D₁ D₂ hAdj S
    set p : ℝ := ∑ y ∈ S, iteratedSubsampledShuffleMech n k R clientMap T D₁ y
    set q : ℝ := ∑ y ∈ S, iteratedSubsampledShuffleMech n k R clientMap T D₂ y
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun y _ ↦ hM.nonneg D₂ y
    have hforall : ∀ r ∈ {r : ℝ | ∃ lam : ℕ, 2 ≤ lam ∧
        r = rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta},
        p ≤ Real.exp r * q + delta := by
      rintro r ⟨lam, hlam, rfl⟩
      exact isCentralDP_iff.mp (hdp_at lam hlam) hAdj S
    have hne : ({r : ℝ | ∃ lam : ℕ, 2 ≤ lam ∧
        r = rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta}).Nonempty :=
      ⟨rdpToDpEps (2 : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ 2) delta, ⟨2, le_rfl, rfl⟩⟩
    by_cases hp_le : p ≤ delta
    · linarith [mul_nonneg (Real.exp_nonneg (cldpSgdOptimalEps n k T ε₀ delta)) hq_nn]
    · push Not at hp_le
      have hq_pos : 0 < q := by
        rcases eq_or_lt_of_le hq_nn with hq0 | hqp
        · obtain ⟨r₀, hr₀⟩ := hne
          have := hforall r₀ hr₀
          rw [← hq0, mul_zero, zero_add] at this
          linarith
        · exact hqp
      have hpos : 0 < (p - delta) / q := div_pos (sub_pos.mpr hp_le) hq_pos
      have hlog_lb : ∀ r ∈ {r : ℝ | ∃ lam : ℕ, 2 ≤ lam ∧
          r = rdpToDpEps (lam : ℝ) ((T : ℝ) * generalUpperBound n k ε₀ lam) delta},
          Real.log ((p - delta) / q) ≤ r := by
        intro r hr
        rw [Real.log_le_iff_le_exp hpos, div_le_iff₀ hq_pos]
        linarith [hforall r hr]
      have hle_sInf : Real.log ((p - delta) / q) ≤ cldpSgdOptimalEps n k T ε₀ delta :=
        le_csInf hne hlog_lb
      have hexp := (Real.log_le_iff_le_exp hpos).mp hle_sInf
      rw [div_le_iff₀ hq_pos] at hexp
      linarith
  · -- Part 2: Transcript-expectation bridge + `T`-step last-iterate convergence.
    intro stepProb
    refine ⟨sgdExpect_eq_sum_iteratedSubsampledShuffleMech Cset η gradVal θ₀ R
      (fun _ θ x ↦ cldpClip L (WithLp.toLp p (gradMap θ x).ofLp)) D_data T (ermObj f D_data), ?_⟩
    have hclip_eq : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n),
        cldpClip L (WithLp.toLp p (gradMap θ (D_data i)).ofLp) =
          WithLp.toLp p (gradMap θ (D_data i)).ofLp := fun θ i ↦
      cldpClip_eq_self_of_norm_le hL
        (norm_withLp_le_of_mem_hilbertSubdiff_dualLipschitz hp hg hdual hL.le
          (hLip (D_data i)) (hgrad θ (D_data i)))
    have hball : ∀ (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n),
        cldpClip L (WithLp.toLp p (gradMap θ (D_data i)).ofLp) ∈ lpBall d p L := fun θ i ↦
      cldpClip_mem_lpBall hp hL _
    have hprob : ∀ t θ, IsProbDist (stepProb t θ) := fun _ θ ↦ by
      have hK := isDiscreteMarkovKernel_subsampledShuffleMech (n := n) (k := k) hkn hR
      exact hK _
    have hunb : ∀ t, ∀ θ ∈ Cset,
        ∃ g₀ ∈ subdiffOn Cset (ermObj f D_data) θ,
          ∀ j : Fin d, ∑ h : histogramSet B k,
            stepProb t θ h * (gradVal t θ h).ofLp j = g₀.ofLp j := by
      intro t θ hθ
      let g₀ : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • ∑ i : Fin n, gradMap θ (D_data i)
      refine ⟨g₀, ?_, fun j ↦ ?_⟩
      · rw [mem_subdiffOn_iff hθ]
        intro y _
        have hsum_sub : ∑ i : Fin n, (f θ (D_data i) + ⟪gradMap θ (D_data i), y - θ⟫_ℝ) ≤
            ∑ i : Fin n, f y (D_data i) :=
          Finset.sum_le_sum fun i _ ↦ mem_hilbertSubdiff_iff.mp (hgrad θ (D_data i)) y
        rw [Finset.sum_add_distrib, ← sum_inner] at hsum_sub
        have hmul := mul_le_mul_of_nonneg_left hsum_sub (inv_nonneg.mpr hn_pos.le)
        rw [mul_add, ← real_inner_smul_left] at hmul
        simpa [ermObj_def, g₀] using hmul
      · have hu := subsampledShuffle_decode_unbiased hk hkn hLdp (hball θ) j
        simpa [stepProb, gradVal, hclip_eq θ, g₀, WithLp.ofLp_smul, WithLp.ofLp_sum] using hu
    have hsec : ∀ t, ∀ θ ∈ Cset,
        ∑ h : histogramSet B k, stepProb t θ h * ‖gradVal t θ h‖ ^ 2 ≤ G ^ 2 := by
      intro _ θ _
      rw [hG_sq]
      exact subsampledShuffle_decode_second_moment_le hp hk hkn hL.le hLdp (hball θ)
    exact stochastic_proj_subgrad_last_iterate_le hclosed hconv hD hG_pos hdiam hθ₀ hθStar
      hprob hunb hsec hT

end IteratedPrivacyAndMainTheorem

end Papers.arxiv_2107_08763

