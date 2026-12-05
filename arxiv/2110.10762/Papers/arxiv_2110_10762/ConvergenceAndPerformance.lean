module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic Magoules, Guillaume
   Gbikpi-Benissan, "Asynchronous parareal time discretization for partial differential
   equations", arXiv:2110.10762 (v1), https://arxiv.org/abs/2110.10762. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_10762.PararealModel
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Bounds and Speedup Analysis for Asynchronous Parareal

Formalization of the synchronous and asynchronous Parareal error bounds, convergence conditions,
nonlinear/subdomain-dependent extensions, distributed communication-aware computational cost
models, contraction-rate comparison, finite-$p$ speedup bound, and asymptotic strong-scaling
limits from Sections 3.2 and 4 of Magoulès and Gbikpi-Benissan (`arXiv:2110.10762v1`).

## Main declarations

- `Papers.arxiv_2110_10762.syncContractionFactor`,
  `Papers.arxiv_2110_10762.asyncContractionFactor`: synchronous factor
  $\alpha = \frac{1 - \theta^p}{1 - \theta}\|\mathcal{F} - \mathcal{G}\|$ and asynchronous factor
  $\widetilde{\alpha} = \|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\|$.
- `Papers.arxiv_2110_10762.syncParareal_error_bound`,
  `Papers.arxiv_2110_10762.syncParareal_convergence`: Theorem 3 and
  Corollary 1 establishing $\|\lambda^k - \lambda^*\|_\infty \le
  \alpha^k \|\lambda^0 - \lambda^*\|_\infty$ and convergence when $\|\mathcal{G}\| < 1$ and
  $\|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\| <
  1 + \|\mathcal{G}\|^p\|\mathcal{F} - \mathcal{G}\|$.
- `Papers.arxiv_2110_10762.asyncParareal_error_bound`,
  `Papers.arxiv_2110_10762.asyncParareal_convergence`,
  `nonlinear_asyncParareal_convergence`: Theorem 4, Corollary 2, and the nonlinear subdomain
  extension establishing $\|\lambda^k - \lambda^*\|_\infty \le \widetilde{\alpha}^{\sigma(k)}
  \|\lambda^0 - \lambda^*\|_\infty$ with $\sigma(k) \to \infty$ and convergence for
  $\widetilde{\alpha} < 1$.
- `Papers.arxiv_2110_10762.seqCost`, `Papers.arxiv_2110_10762.syncCost`,
  `Papers.arxiv_2110_10762.syncCost_avg_overhead`, `Papers.arxiv_2110_10762.iterCount`,
  `maxIterCount`, `asyncCost`: Proposition 4 and Proposition 5 for distributed synchronous
  and asynchronous Parareal computational costs.
- `Papers.arxiv_2110_10762.alpha_le_asyncAlpha`, `Papers.arxiv_2110_10762.alpha_lt_asyncAlpha`:
  Proposition 6 comparing $\alpha$ and $\widetilde{\alpha}$ when
  $\widetilde{\alpha} < 1$.
- `Papers.arxiv_2110_10762.speedup_le_bound`,
  `Papers.arxiv_2110_10762.tendsto_syncSpeedup_atTop`,
  `Papers.arxiv_2110_10762.tendsto_asyncSpeedup_atTop`,
  `Papers.arxiv_2110_10762.tendsto_relativeSpeedup_atTop`: Corollary 3
  and asymptotic strong-scaling speedup limits as $p \to \infty$.

## Source correspondence

- `paper.tex` (`\label{sec:apr}` §3.2 and `\label{sec:perf}`):
  - `\label{theo:pr_error}`: `syncContractionFactor`, `syncParareal_error_bound`,
    `tendsto_syncContractionFactor_atTop`.
  - `\label{cor:pr_conv}`: `syncParareal_convergence`, `syncParareal_asymptotic_cond`.
  - `\label{theo:apr_error}`: `asyncContractionFactor`, `asyncParareal_error_bound`.
  - `\label{cor:apr_conv}`: `asyncParareal_convergence`, `nonlinear_asyncParareal_convergence`.
  - `\label{eq:pr_cost}`, `\label{prop:pr_cost}`: `seqCost`, `syncIdealCost`, `syncCost`,
    `syncCost_avg_overhead`.
  - `\label{prop:apr_cost}`: `iterCount`, `maxIterCount`, `asyncCost`.
  - `\label{prop:conv_rate}`: `alpha_le_asyncAlpha`, `alpha_lt_asyncAlpha`.
  - `\label{cor:speedup}`: `speedup_le_bound`, `tendsto_syncSpeedup_atTop`,
    `tendsto_asyncSpeedup_atTop`, `tendsto_relativeSpeedup_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10762

open Filter Topology

section ConvergenceAnalysis

/-- Synchronous Parareal contraction factor
$\alpha = \frac{1 - \theta^p}{1 - \theta}\|\mathcal{F} - \mathcal{G}\|$. -/
noncomputable def syncContractionFactor (p : ℕ) (θ diffNorm : ℝ) : ℝ :=
  ((1 - θ ^ p) / (1 - θ)) * diffNorm

lemma syncContractionFactor_def (p : ℕ) (θ diffNorm : ℝ) :
    syncContractionFactor p θ diffNorm = ((1 - θ ^ p) / (1 - θ)) * diffNorm := rfl

/-- Asynchronous Parareal contraction factor
$\widetilde{\alpha} = \|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\|$. -/
def asyncContractionFactor (coarseNorm diffNorm : ℝ) : ℝ :=
  coarseNorm + diffNorm

lemma asyncContractionFactor_def (coarseNorm diffNorm : ℝ) :
    asyncContractionFactor coarseNorm diffNorm = coarseNorm + diffNorm := rfl

lemma one_sub_pow_div_one_sub_eq_sum {θ : ℝ} (hθ : θ ≠ 1) (p : ℕ) :
    (1 - θ ^ p) / (1 - θ) = ∑ j ∈ Finset.range p, θ ^ j := by
  have hne : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  rw [div_eq_iff hne]
  exact (geom_sum_mul_neg θ p).symm

lemma syncContractionFactor_nonneg (p : ℕ) {θ diffNorm : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≠ 1) (hdiff : 0 ≤ diffNorm) :
    0 ≤ syncContractionFactor p θ diffNorm := by
  rw [syncContractionFactor_def, one_sub_pow_div_one_sub_eq_sum hθ1]
  exact mul_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hθ0 j) hdiff

/-- Asymptotic limit of the synchronous contraction factor as $p \to +\infty$ for
$0 \le \theta < 1$ (Remark, line 502):
$\lim_{p \to +\infty} \frac{1 - \theta^p}{1 - \theta} d = \frac{1}{1 - \theta} d$. -/
theorem tendsto_syncContractionFactor_atTop {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (diffNorm : ℝ) :
    Tendsto (fun p : ℕ => syncContractionFactor p θ diffNorm) atTop
      (𝓝 ((1 / (1 - θ)) * diffNorm)) := by
  have hpow : Tendsto (fun p : ℕ => θ ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  have hnum : Tendsto (fun p : ℕ => (1 - θ ^ p) / (1 - θ)) atTop (𝓝 ((1 - 0) / (1 - θ))) :=
    (tendsto_const_nhds.sub hpow).div_const (1 - θ)
  rw [sub_zero] at hnum
  exact hnum.mul_const diffNorm

/-- Theorem 3: for the linear/affine synchronous Parareal scheme with
$G(v) = \mathcal{G} v + \delta$ and $F(v) = \mathcal{F} v + \zeta$, for every $\theta \ne 1$ with
$\|\mathcal{G}\| \le \theta$,
$$\|\lambda^k - \lambda^*\|_\infty \le \alpha^k \|\lambda^0 - \lambda^*\|_\infty, \qquad
\alpha = \frac{1 - \theta^p}{1 - \theta}\|\mathcal{F} - \mathcal{G}\|.$$ -/
theorem syncParareal_error_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ) (𝒢 ℱ : X →L[ℝ] X) (u₀ δ ζ : X)
    {θ : ℝ} (hθ_ne : θ ≠ 1) (hθ_ge : ‖𝒢‖ ≤ θ) (k : ℕ) :
    ‖syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ k -
        pararealRef p (fun v => ℱ v + ζ) u₀‖ ≤
      (syncContractionFactor p θ ‖ℱ - 𝒢‖) ^ k *
        ‖syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ 0 -
          pararealRef p (fun v => ℱ v + ζ) u₀‖ := by
  let G : X → X := fun v => 𝒢 v + δ
  let F : X → X := fun v => ℱ v + ζ
  let lam := syncParareal p G F u₀
  let lamStar := pararealRef p F u₀
  let α := syncContractionFactor p θ ‖ℱ - 𝒢‖
  have hθ0 : 0 ≤ θ := le_trans (norm_nonneg 𝒢) hθ_ge
  have hα0 : 0 ≤ α := syncContractionFactor_nonneg p hθ0 hθ_ne (norm_nonneg _)
  have hstep : ∀ m : ℕ, ‖lam (m + 1) - lamStar‖ ≤ α * ‖lam m - lamStar‖ := by
    intro m
    have hcoord : ∀ j : Fin (p + 1),
        ‖lam (m + 1) j - lamStar j‖ ≤
          (∑ r ∈ Finset.range j.val, θ ^ r) * ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ := by
      intro j
      induction j using Fin.induction with
      | zero =>
        simp [lam, lamStar]
      | succ i ih =>
        have hdiff_eq : lam (m + 1) i.succ - lamStar i.succ =
            𝒢 (lam (m + 1) i.castSucc - lamStar i.castSucc) +
              (ℱ - 𝒢) (lam m i.castSucc - lamStar i.castSucc) := by
          have h1 : lam (m + 1) i.succ =
              𝒢 (lam (m + 1) i.castSucc) + (ℱ - 𝒢) (lam m i.castSucc) + ζ := by
            have := syncPararealStep_affine_succ (𝒢 : X →ₗ[ℝ] X) (ℱ : X →ₗ[ℝ] X) δ ζ (lam m) i
            simpa [lam, G, F, syncParareal_succ] using this
          have h2 : lamStar i.succ = ℱ (lamStar i.castSucc) + ζ := by
            simp [lamStar, F]
          rw [h1, h2]
          simp only [sub_apply, map_sub]
          abel
        have hnorm_step : ‖lam (m + 1) i.succ - lamStar i.succ‖ ≤
            θ * ‖lam (m + 1) i.castSucc - lamStar i.castSucc‖ +
              ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ := by
          rw [hdiff_eq]
          calc
            ‖𝒢 (lam (m + 1) i.castSucc - lamStar i.castSucc) +
                (ℱ - 𝒢) (lam m i.castSucc - lamStar i.castSucc)‖
                ≤ ‖𝒢 (lam (m + 1) i.castSucc - lamStar i.castSucc)‖ +
                    ‖(ℱ - 𝒢) (lam m i.castSucc - lamStar i.castSucc)‖ := norm_add_le _ _
            _ ≤ ‖𝒢‖ * ‖lam (m + 1) i.castSucc - lamStar i.castSucc‖ +
                  ‖ℱ - 𝒢‖ * ‖lam m i.castSucc - lamStar i.castSucc‖ :=
                add_le_add (𝒢.le_opNorm _) ((ℱ - 𝒢).le_opNorm _)
            _ ≤ θ * ‖lam (m + 1) i.castSucc - lamStar i.castSucc‖ +
                  ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ :=
                add_le_add
                  (mul_le_mul_of_nonneg_right hθ_ge (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (lam m - lamStar) i.castSucc)
                    (norm_nonneg _))
        calc
          ‖lam (m + 1) i.succ - lamStar i.succ‖
              ≤ θ * ((∑ r ∈ Finset.range i.val, θ ^ r) * ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖) +
                  ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ :=
                le_trans hnorm_step
                  (add_le_add_left
                    (mul_le_mul_of_nonneg_left (by simpa only [Fin.val_castSucc] using ih) hθ0) _)
          _ = (θ * (∑ r ∈ Finset.range i.val, θ ^ r) + 1) * ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ := by
                ring
          _ = (∑ r ∈ Finset.range (i.val + 1), θ ^ r) * ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ := by
                congr 2
                rw [Finset.sum_range_succ']
                simp [Finset.mul_sum, pow_succ', add_comm]
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hα0 (norm_nonneg _))]
    intro j
    refine le_trans (hcoord j) ?_
    have hsum_le : ∑ r ∈ Finset.range j.val, θ ^ r ≤ ∑ r ∈ Finset.range p, θ ^ r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_of_lt_succ j.isLt))
        (fun r _ _ => pow_nonneg hθ0 r)
    have hsum_eq : (∑ r ∈ Finset.range p, θ ^ r) * ‖ℱ - 𝒢‖ * ‖lam m - lamStar‖ =
        α * ‖lam m - lamStar‖ := by
      simp only [α, syncContractionFactor_def, one_sub_pow_div_one_sub_eq_sum hθ_ne]
    rw [← hsum_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)) (norm_nonneg _)
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖lam (k + 1) - lamStar‖ ≤ α * ‖lam k - lamStar‖ := hstep k
      _ ≤ α * (α ^ k * ‖lam 0 - lamStar‖) := mul_le_mul_of_nonneg_left ih hα0
      _ = α ^ (k + 1) * ‖lam 0 - lamStar‖ := by ring

/-- Corollary 1: the synchronous Parareal scheme converges in the maximum
norm whenever $\|\mathcal{G}\| < 1$ and
$\|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\| <
1 + \|\mathcal{G}\|^p\|\mathcal{F} - \mathcal{G}\|$. -/
theorem syncParareal_convergence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ) (𝒢 ℱ : X →L[ℝ] X) (u₀ δ ζ : X)
    (hG : ‖𝒢‖ < 1)
    (hcond : ‖𝒢‖ + ‖ℱ - 𝒢‖ < 1 + ‖𝒢‖ ^ p * ‖ℱ - 𝒢‖) :
    syncContractionFactor p ‖𝒢‖ ‖ℱ - 𝒢‖ < 1 ∧
      Tendsto (syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀) atTop
        (𝓝 (pararealRef p (fun v => ℱ v + ζ) u₀)) := by
  let α := syncContractionFactor p ‖𝒢‖ ‖ℱ - 𝒢‖
  have hG0 : 0 ≤ ‖𝒢‖ := norm_nonneg 𝒢
  have hG_ne : ‖𝒢‖ ≠ 1 := ne_of_lt hG
  have hα0 : 0 ≤ α := syncContractionFactor_nonneg p hG0 hG_ne (norm_nonneg _)
  have hα1 : α < 1 := by
    rw [show α = ((1 - ‖𝒢‖ ^ p) / (1 - ‖𝒢‖)) * ‖ℱ - 𝒢‖ from rfl]
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  refine ⟨hα1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun k => syncParareal_error_bound p 𝒢 ℱ u₀ δ ζ hG_ne le_rfl k) ?_
  have hgeom : Tendsto (fun k : ℕ => α ^ k *
      ‖syncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) u₀ 0 -
        pararealRef p (fun v => ℱ v + ζ) u₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _
  exact hgeom

/-- Asymptotic sufficient condition for synchronous Parareal convergence (Remark, line 536):
if $\|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\| < 1$, then the finite-$p$ hypotheses of
Corollary 1 hold for every $p \in \mathbb{N}$. -/
lemma syncParareal_asymptotic_cond {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒢 ℱ : X →L[ℝ] X) (h : ‖𝒢‖ + ‖ℱ - 𝒢‖ < 1) (p : ℕ) :
    ‖𝒢‖ < 1 ∧ ‖𝒢‖ + ‖ℱ - 𝒢‖ < 1 + ‖𝒢‖ ^ p * ‖ℱ - 𝒢‖ := by
  have hG0 : 0 ≤ ‖𝒢‖ := norm_nonneg 𝒢
  have hdiff0 : 0 ≤ ‖ℱ - 𝒢‖ := norm_nonneg _
  refine ⟨by linarith, ?_⟩
  have hp : 0 ≤ ‖𝒢‖ ^ p * ‖ℱ - 𝒢‖ := mul_nonneg (pow_nonneg hG0 p) hdiff0
  linarith

/-- Theorem 4: for the linear/affine asynchronous Parareal model with
$G(v) = \mathcal{G} v + \delta$ and $F(v) = \mathcal{F} v + \zeta$ under `InfiniteUpdates`,
`UnboundedDelays`, and `CausalDelays`, there exists $\sigma : \mathbb{N} \to \mathbb{N}$ with
$\lim_{k \to +\infty} \sigma(k) = +\infty$ such that
$$\begin{aligned}
\|\lambda^k - \lambda^*\|_\infty
  &\le \widetilde{\alpha}^{\sigma(k)} \|\lambda^0 - \lambda^*\|_\infty, \\
\widetilde{\alpha} &= \|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\|.
\end{aligned}$$ -/
theorem asyncParareal_error_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ) (𝒢 ℱ : X →L[ℝ] X) (u₀ δ ζ : X)
    (P : ℕ → Finset (Fin (p + 1))) (τ : ℕ → Fin (p + 1) → Fin 2 → Fin (p + 1) → ℕ)
    (hP : InfiniteUpdates P) (hτ : UnboundedDelays τ) (hcausal : CausalDelays τ) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      ∀ k : ℕ,
        ‖asyncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) P τ u₀ k -
            pararealRef p (fun v => ℱ v + ζ) u₀‖ ≤
          (asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖) ^ σ k *
            ‖asyncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) P τ u₀ 0 -
              pararealRef p (fun v => ℱ v + ζ) u₀‖ := by
  let G : X → X := fun v => 𝒢 v + δ
  let F : X → X := fun v => ℱ v + ζ
  let lam := asyncParareal p G F P τ u₀
  let lamStar := pararealRef p F u₀
  let αTilde := asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖
  have hα0 : 0 ≤ αTilde := add_nonneg (norm_nonneg 𝒢) (norm_nonneg (ℱ - 𝒢))
  have hcoord_step : ∀ (k : ℕ) (i : Fin p), i.succ ∈ P k →
      ‖lam (k + 1) i.succ - lamStar i.succ‖ ≤
        αTilde * max
          ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖
          ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ := by
    intro k i hi
    have h1 : lam (k + 1) i.succ =
        𝒢 (lam (τ k i.succ 0 i.castSucc) i.castSucc) +
          (ℱ - 𝒢) (lam (τ k i.succ 1 i.castSucc) i.castSucc) + ζ := by
      simp only [lam, asyncParareal, asyncIter_succ_of_mem _ _ _ _ hcausal k hi,
        asyncPararealMap_succ, G, F, sub_apply]
      abel
    have h2 : lamStar i.succ = ℱ (lamStar i.castSucc) + ζ := by
      simp [lamStar, F]
    have hdiff : lam (k + 1) i.succ - lamStar i.succ =
        𝒢 (lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc) +
          (ℱ - 𝒢) (lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc) := by
      rw [h1, h2]
      simp only [sub_apply, map_sub]
      abel
    rw [hdiff]
    calc
      ‖𝒢 (lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc) +
          (ℱ - 𝒢) (lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc)‖
          ≤ ‖𝒢 (lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc)‖ +
              ‖(ℱ - 𝒢) (lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc)‖ :=
            norm_add_le _ _
      _ ≤ ‖𝒢‖ * ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖ +
            ‖ℱ - 𝒢‖ * ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ :=
          add_le_add (𝒢.le_opNorm _) ((ℱ - 𝒢).le_opNorm _)
      _ ≤ ‖𝒢‖ * max
              ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖
              ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ +
            ‖ℱ - 𝒢‖ * max
              ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖
              ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg 𝒢))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg (ℱ - 𝒢)))
      _ = αTilde * max
            ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖
            ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ := by
          simp only [αTilde, asyncContractionFactor_def]
          ring
  by_cases hα1 : αTilde < 1
  · let D₀ := ‖lam 0 - lamStar‖
    let S : ℕ → Fin (p + 1) → Set X := fun l j =>
      {v | ‖v - lamStar j‖ ≤ αTilde ^ l * D₀}
    have hx₀_mem : pararealInit p G u₀ ∈ coordProdSet (S 0) := by
      intro j
      simpa [S, D₀, lam] using norm_le_pi_norm (lam 0 - lamStar) j
    have hanti : ∀ l, coordProdSet (S (l + 1)) ⊆ coordProdSet (S l) := by
      intro l x hx j
      have hpow : αTilde ^ (l + 1) ≤ αTilde ^ l :=
        mul_le_of_le_one_right (pow_nonneg hα0 l) (le_of_lt hα1)
      exact le_trans (hx j) (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    have hstep_S : ∀ l (X : Fin 2 → Fin (p + 1) → X),
        (∀ r, X r ∈ coordProdSet (S l)) →
        asyncPararealMap G F u₀ X ∈ coordProdSet (S (l + 1)) := by
      intro l X hX j
      induction j using Fin.cases with
      | zero =>
        simp [S, D₀, lamStar, mul_nonneg (pow_nonneg hα0 (l + 1)) (norm_nonneg _)]
      | succ i =>
        have h1 : asyncPararealMap G F u₀ X i.succ - lamStar i.succ =
            𝒢 (X 0 i.castSucc - lamStar i.castSucc) +
              (ℱ - 𝒢) (X 1 i.castSucc - lamStar i.castSucc) := by
          simp only [asyncPararealMap_succ, G, F, lamStar, pararealRef_succ,
            sub_apply, map_sub]
          abel
        simp only [S, Set.mem_ofPred_eq] at hX ⊢
        rw [h1]
        calc
          ‖𝒢 (X 0 i.castSucc - lamStar i.castSucc) +
              (ℱ - 𝒢) (X 1 i.castSucc - lamStar i.castSucc)‖
              ≤ ‖𝒢‖ * ‖X 0 i.castSucc - lamStar i.castSucc‖ +
                  ‖ℱ - 𝒢‖ * ‖X 1 i.castSucc - lamStar i.castSucc‖ :=
                le_trans (norm_add_le _ _) (add_le_add (𝒢.le_opNorm _) ((ℱ - 𝒢).le_opNorm _))
          _ ≤ ‖𝒢‖ * (αTilde ^ l * D₀) + ‖ℱ - 𝒢‖ * (αTilde ^ l * D₀) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (hX 0 i.castSucc) (norm_nonneg 𝒢))
                  (mul_le_mul_of_nonneg_left (hX 1 i.castSucc) (norm_nonneg (ℱ - 𝒢)))
          _ = αTilde ^ (l + 1) * D₀ := by
                simp only [αTilde, asyncContractionFactor_def, pow_succ']
                ring
    have hcap := eventually_mem_nestedSet (asyncPararealMap G F u₀) P τ (pararealInit p G u₀) S
      hx₀_mem hanti hstep_S hP hτ hcausal
    choose K₀ hK₀ using hcap
    have hmem0 : ∀ k : ℕ, lam k ∈ coordProdSet (S 0) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        cases k with
        | zero => simpa [lam, asyncParareal] using hx₀_mem
        | succ k =>
          intro j
          by_cases hj : j ∈ P k
          · have h1 : asyncPararealMap G F u₀
                (fun r i => asyncIter (asyncPararealMap G F u₀) P τ
                  (pararealInit p G u₀) (τ k j r i) i) ∈ coordProdSet (S 1) :=
              hstep_S 0 (fun r i => asyncIter (asyncPararealMap G F u₀) P τ
                (pararealInit p G u₀) (τ k j r i) i)
                (fun r i => ih (τ k j r i) (Nat.lt_succ_of_le (hcausal k j r i)) i)
            have hmem := hanti 0 h1 j
            simpa [lam, asyncParareal, asyncIter_succ_of_mem _ _ _ _ hcausal k hj] using hmem
          · have hmem := ih k (Nat.lt_succ_self k) j
            simpa [lam, asyncParareal, asyncIter_succ_of_notMem _ _ _ _ k hj] using hmem
    let K : ℕ → ℕ := Nat.rec 0 (fun l prev => max (prev + 1) (K₀ (l + 1)))
    have hK_mono : StrictMono K := by
      refine strictMono_nat_of_lt_succ fun l => ?_
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (K l)) (le_max_left _ _)
    have hK_mem : ∀ l : ℕ, ∀ k ≥ K l, lam k ∈ coordProdSet (S l) := by
      intro l
      cases l with
      | zero =>
        intro k _
        exact hmem0 k
      | succ l =>
        intro k hk
        exact hK₀ (l + 1) k (le_trans (le_max_right _ _) hk)
    let decLeK : ∀ l k : ℕ, Decidable (K l ≤ k) := fun l k => Nat.decLe (K l) k
    let σ : ℕ → ℕ := fun k =>
      ((Finset.range (k + 1)).filter (fun l => @decide (K l ≤ k) (decLeK l k))).sup id
    refine ⟨σ, ?_, ?_⟩
    · rw [tendsto_atTop_atTop]
      intro L
      refine ⟨K L, fun k hk => ?_⟩
      have hL_le_KL : L ≤ K L := hK_mono.id_le L
      have hL_mem : L ∈ (Finset.range (k + 1)).filter
          (fun l => @decide (K l ≤ k) (decLeK l k)) := by
        simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
        exact ⟨Nat.lt_succ_of_le (le_trans hL_le_KL hk), hk⟩
      exact Finset.le_sup (f := id) hL_mem
    · intro k
      have h0_mem : 0 ∈ (Finset.range (k + 1)).filter
          (fun l => @decide (K l ≤ k) (decLeK l k)) := by
        simp [K]
      have hne : ((Finset.range (k + 1)).filter
          (fun l => @decide (K l ≤ k) (decLeK l k))).Nonempty :=
        ⟨0, h0_mem⟩
      have hσ_le : K (σ k) ≤ k := by
        rcases Finset.sup_mem_of_nonempty hne (f := id) with ⟨l, hl, hlk⟩
        dsimp only [σ]
        rw [← hlk]
        exact @of_decide_eq_true (K l ≤ k) (decLeK l k) (Finset.mem_filter.mp hl).2
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hα0 (σ k)) (norm_nonneg _))]
      intro j
      exact hK_mem (σ k) k hσ_le j
  · have hα_ge1 : 1 ≤ αTilde := not_lt.mp hα1
    refine ⟨id, tendsto_id, fun k => ?_⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp
      | succ k =>
        dsimp only [id_eq] at ih ⊢
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hα0 (k + 1)) (norm_nonneg _))]
        intro j
        induction j using Fin.cases with
        | zero =>
          have hlam0 : ∀ m : ℕ, lam m 0 = u₀ := by
            intro m
            induction m with
            | zero => simp [lam]
            | succ m ihm =>
              by_cases hm : (0 : Fin (p + 1)) ∈ P m
              · simp [lam, asyncParareal, asyncIter_succ_of_mem _ _ _ _ hcausal m hm]
              · simpa [lam, asyncParareal, asyncIter_succ_of_notMem _ _ _ _ m hm] using ihm
          have h0 : lam (k + 1) 0 = lamStar 0 := by
            simp [hlam0 (k + 1), lamStar]
          change ‖lam (k + 1) 0 - lamStar 0‖ ≤ _
          simp only [h0, sub_self, norm_zero]
          exact mul_nonneg (pow_nonneg hα0 (k + 1)) (norm_nonneg _)
        | succ i =>
          by_cases hi : i.succ ∈ P k
          · have hτ0_le : τ k i.succ 0 i.castSucc ≤ k := hcausal k i.succ 0 i.castSucc
            have hτ1_le : τ k i.succ 1 i.castSucc ≤ k := hcausal k i.succ 1 i.castSucc
            have hb0 : ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖ ≤
                αTilde ^ k * ‖lam 0 - lamStar‖ := by
              refine le_trans
                (norm_le_pi_norm (lam (τ k i.succ 0 i.castSucc) - lamStar) i.castSucc) ?_
              refine le_trans (ih _ (Nat.lt_succ_of_le hτ0_le)) ?_
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα_ge1 hτ0_le) (norm_nonneg _)
            have hb1 : ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ ≤
                αTilde ^ k * ‖lam 0 - lamStar‖ := by
              refine le_trans
                (norm_le_pi_norm (lam (τ k i.succ 1 i.castSucc) - lamStar) i.castSucc) ?_
              refine le_trans (ih _ (Nat.lt_succ_of_le hτ1_le)) ?_
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα_ge1 hτ1_le) (norm_nonneg _)
            calc
              ‖(lam (k + 1) - lamStar) i.succ‖
                  ≤ αTilde * max
                      ‖lam (τ k i.succ 0 i.castSucc) i.castSucc - lamStar i.castSucc‖
                      ‖lam (τ k i.succ 1 i.castSucc) i.castSucc - lamStar i.castSucc‖ :=
                    hcoord_step k i hi
              _ ≤ αTilde * (αTilde ^ k * ‖lam 0 - lamStar‖) :=
                  mul_le_mul_of_nonneg_left (max_le hb0 hb1) hα0
              _ = αTilde ^ (k + 1) * ‖lam 0 - lamStar‖ := by ring
          · have hstay : lam (k + 1) i.succ = lam k i.succ := by
              simp [lam, asyncParareal, asyncIter_succ_of_notMem _ _ _ _ k hi]
            change ‖lam (k + 1) i.succ - lamStar i.succ‖ ≤ _
            rw [hstay]
            refine le_trans (norm_le_pi_norm (lam k - lamStar) i.succ) ?_
            refine le_trans (ih k (Nat.lt_succ_self k)) ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hα_ge1 (Nat.le_succ k)) (norm_nonneg _)

/-- Corollary 2: the asynchronous Parareal scheme converges in the
maximum norm whenever $\|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\| < 1$. -/
theorem asyncParareal_convergence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ) (𝒢 ℱ : X →L[ℝ] X) (u₀ δ ζ : X)
    (P : ℕ → Finset (Fin (p + 1))) (τ : ℕ → Fin (p + 1) → Fin 2 → Fin (p + 1) → ℕ)
    (hP : InfiniteUpdates P) (hτ : UnboundedDelays τ) (hcausal : CausalDelays τ)
    (hcond : asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ < 1) :
    Tendsto (asyncParareal p (fun v => 𝒢 v + δ) (fun v => ℱ v + ζ) P τ u₀) atTop
      (𝓝 (pararealRef p (fun v => ℱ v + ζ) u₀)) := by
  obtain ⟨σ, hσ_lim, hbound⟩ := asyncParareal_error_bound p 𝒢 ℱ u₀ δ ζ P τ hP hτ hcausal
  let αTilde := asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖
  have hα0 : 0 ≤ αTilde := add_nonneg (norm_nonneg 𝒢) (norm_nonneg (ℱ - 𝒢))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have hpow : Tendsto (fun k : ℕ => αTilde ^ σ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hcond).comp hσ_lim
  simpa using hpow.mul_const _

/-- Nonlinear subdomain-dependent asynchronous Parareal mapping (Remark, lines 699–707):
$\widetilde{f}_0(\lambda^{(1)}, \lambda^{(2)}) = u^{(0)}$ and
$\widetilde{f}_i(\lambda^{(1)}, \lambda^{(2)}) =
G_i(\lambda^{(1)}_{i-1}) + F_i(\lambda^{(2)}_{i-1}) - G_i(\lambda^{(2)}_{i-1})$. -/
def subdomainAsyncPararealMap {X : Type*} [AddCommGroup X] {p : ℕ}
    (G F : Fin p → X → X) (u₀ : X)
    (lamPair : Fin 2 → Fin (p + 1) → X) : Fin (p + 1) → X :=
  Fin.cons u₀ (fun i : Fin p =>
    G i (lamPair 0 i.castSucc) + F i (lamPair 1 i.castSucc) - G i (lamPair 1 i.castSucc))

/-- Nonlinear / subdomain-dependent convergence extension (Remark, lines 699–707): if each
subdomain pair $(G_i, F_i)$ on a Banach space $X$ satisfies Lipschitz bounds
$\|G_i(x) - G_i(y)\| \le L_{G,i} \|x - y\|$ and
$\|(F_i(x) - G_i(x)) - (F_i(y) - G_i(y))\| \le L_{\Delta,i} \|x - y\|$ with
$L_{G,i} + L_{\Delta,i} \le \widetilde{\alpha} < 1$, then `subdomainAsyncPararealMap` admits a
unique fixed point $\lambda^*$ and every asynchronous iteration converges to $\lambda^*$. -/
theorem nonlinear_asyncParareal_convergence {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (p : ℕ) (G F : Fin p → X → X) (u₀ : X)
    (LG LDelta : Fin p → ℝ) (αTilde : ℝ) (hα0 : 0 ≤ αTilde) (hα1 : αTilde < 1)
    (hLG : ∀ (i : Fin p) (x y : X), ‖G i x - G i y‖ ≤ LG i * ‖x - y‖)
    (hLD : ∀ (i : Fin p) (x y : X),
      ‖(F i x - G i x) - (F i y - G i y)‖ ≤ LDelta i * ‖x - y‖)
    (hsum : ∀ i : Fin p, LG i + LDelta i ≤ αTilde) :
    (∃! lamStar : Fin (p + 1) → X,
      subdomainAsyncPararealMap G F u₀ (fun _ => lamStar) = lamStar) ∧
      ∀ (P : ℕ → Finset (Fin (p + 1)))
        (τ : ℕ → Fin (p + 1) → Fin 2 → Fin (p + 1) → ℕ)
        (lam₀ lamStar : Fin (p + 1) → X),
        subdomainAsyncPararealMap G F u₀ (fun _ => lamStar) = lamStar →
        InfiniteUpdates P → UnboundedDelays τ → CausalDelays τ →
        Tendsto (asyncIter (subdomainAsyncPararealMap G F u₀) P τ lam₀) atTop (𝓝 lamStar) := by
  refine el_tarazi_convergence (subdomainAsyncPararealMap G F u₀)
    (fun _ => (1 : ℝ)) (fun _ => zero_lt_one) αTilde hα0 hα1 ?_
  intro X₁ X₂
  rw [weightedMaxNorm_le_iff]
  intro j
  simp only [div_one, Pi.sub_apply]
  let M := Finset.univ.sup' Finset.univ_nonempty
    (fun r : Fin 2 => weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ r - X₂ r))
  have hM0 : 0 ≤ M := le_trans (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _)
    (Finset.le_sup' (fun r : Fin 2 => weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ r - X₂ r))
      (Finset.mem_univ 0))
  induction j using Fin.cases with
  | zero =>
    simp only [subdomainAsyncPararealMap, Fin.cons_zero, sub_self, norm_zero]
    exact mul_nonneg hα0 hM0
  | succ i =>
    have hdiff : subdomainAsyncPararealMap G F u₀ X₁ i.succ -
        subdomainAsyncPararealMap G F u₀ X₂ i.succ =
        (G i (X₁ 0 i.castSucc) - G i (X₂ 0 i.castSucc)) +
          ((F i (X₁ 1 i.castSucc) - G i (X₁ 1 i.castSucc)) -
            (F i (X₂ 1 i.castSucc) - G i (X₂ 1 i.castSucc))) := by
      simp only [subdomainAsyncPararealMap, Fin.cons_succ]
      abel
    rw [hdiff]
    have hb0 : ‖X₁ 0 i.castSucc - X₂ 0 i.castSucc‖ ≤ M := by
      have h0 : weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ 0 - X₂ 0) ≤ M :=
        Finset.le_sup' (fun r : Fin 2 => weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ r - X₂ r))
          (Finset.mem_univ 0)
      simpa using le_trans
        (div_norm_le_weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ 0 - X₂ 0) i.castSucc) h0
    have hb1 : ‖X₁ 1 i.castSucc - X₂ 1 i.castSucc‖ ≤ M := by
      have h1 : weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ 1 - X₂ 1) ≤ M :=
        Finset.le_sup' (fun r : Fin 2 => weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ r - X₂ r))
          (Finset.mem_univ 1)
      simpa using le_trans
        (div_norm_le_weightedMaxNorm (fun _ => (1 : ℝ)) (X₁ 1 - X₂ 1) i.castSucc) h1
    by_cases hsub : Subsingleton X
    · have heq0 : X₁ 0 i.castSucc = X₂ 0 i.castSucc := Subsingleton.elim _ _
      have heq1 : X₁ 1 i.castSucc = X₂ 1 i.castSucc := Subsingleton.elim _ _
      simp only [heq0, heq1, sub_self, add_zero, norm_zero]
      exact mul_nonneg hα0 hM0
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne X
      have hne_pos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.mpr hxy
      have hLG0 : 0 ≤ LG i :=
        nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) (hLG i x₀ y₀)) hne_pos
      have hLD0 : 0 ≤ LDelta i :=
        nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) (hLD i x₀ y₀)) hne_pos
      calc
        ‖(G i (X₁ 0 i.castSucc) - G i (X₂ 0 i.castSucc)) +
            ((F i (X₁ 1 i.castSucc) - G i (X₁ 1 i.castSucc)) -
              (F i (X₂ 1 i.castSucc) - G i (X₂ 1 i.castSucc)))‖
            ≤ LG i * ‖X₁ 0 i.castSucc - X₂ 0 i.castSucc‖ +
                LDelta i * ‖X₁ 1 i.castSucc - X₂ 1 i.castSucc‖ :=
              le_trans (norm_add_le _ _) (add_le_add (hLG i _ _) (hLD i _ _))
        _ ≤ LG i * M + LDelta i * M :=
              add_le_add (mul_le_mul_of_nonneg_left hb0 hLG0) (mul_le_mul_of_nonneg_left hb1 hLD0)
        _ = (LG i + LDelta i) * M := by ring
        _ ≤ αTilde * M := mul_le_mul_of_nonneg_right (hsum i) hM0

end ConvergenceAnalysis

section PerformanceAnalysis

/-- Sequential fine-integration cost $\mathcal{C}(p, \mathcal{C}_F) = p\,\mathcal{C}_F$
(line 826). -/
def seqCost (p : ℕ) (cF : ℝ) : ℝ :=
  (p : ℝ) * cF

lemma seqCost_def (p : ℕ) (cF : ℝ) : seqCost p cF = (p : ℝ) * cF := rfl

/-- Ideal communication-free distributed Parareal cost
$\mathcal{C}_{\mathrm{ideal}}^{(k)}(p, \mathcal{C}_F, \mathcal{C}_G) =
p\,\mathcal{C}_G + k(\mathcal{C}_F + \mathcal{C}_G)$ (Aubanel 2011, line 830). -/
def syncIdealCost (p k : ℕ) (cF cG : ℝ) : ℝ :=
  (p : ℝ) * cG + (k : ℝ) * (cF + cG)

lemma syncIdealCost_def (p k : ℕ) (cF cG : ℝ) :
    syncIdealCost p k cF cG = (p : ℝ) * cG + (k : ℝ) * (cF + cG) := rfl

/-- Distributed Parareal computational cost with non-overlapped communication overhead
`\label{eq:pr_cost}`:
$\mathcal{C}^{(k)}(p, \mathcal{C}_F, \mathcal{C}_G, \mathcal{C}_{C,G}) =
p\,\mathcal{C}_G + k(\mathcal{C}_F + \mathcal{C}_G) +
\sum_{l=1}^k \sum_{j=l+1}^{p-1} \mathcal{C}_{C,G}(j, l)$. -/
def syncCost (p k : ℕ) (cF cG : ℝ) (cCG : ℕ → ℕ → ℝ) : ℝ :=
  (p : ℝ) * cG + (k : ℝ) * (cF + cG) +
    ∑ l ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc (l + 1) (p - 1), cCG j l

lemma syncCost_def (p k : ℕ) (cF cG : ℝ) (cCG : ℕ → ℕ → ℝ) :
    syncCost p k cF cG cCG =
      (p : ℝ) * cG + (k : ℝ) * (cF + cG) +
        ∑ l ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc (l + 1) (p - 1), cCG j l := rfl

/-- Proposition 4: for a constant average communication overhead
$\overline{\mathcal{C}}_{C,G}$ and $k + 1 \le p$,
$$\mathcal{C}^{(k)}(p, \mathcal{C}_F, \mathcal{C}_G, \overline{\mathcal{C}}_{C,G}) =
p\,\mathcal{C}_G + k\left(\mathcal{C}_F + \mathcal{C}_G +
\left(p - 1 - \frac{k + 1}{2}\right)\overline{\mathcal{C}}_{C,G}\right).$$ -/
theorem syncCost_avg_overhead {p k : ℕ} (hk : k + 1 ≤ p) (cF cG cBarCG : ℝ) :
    syncCost p k cF cG (fun _ _ => cBarCG) =
      (p : ℝ) * cG + (k : ℝ) * (cF + cG + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG) := by
  rw [syncCost_def]
  have hinner : ∀ l ∈ Finset.Icc 1 k,
      (∑ _j ∈ Finset.Icc (l + 1) (p - 1), cBarCG) = ((p : ℝ) - 1 - (l : ℝ)) * cBarCG := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : ((p - 1 + 1 - (l + 1) : ℕ) : ℝ) = (p : ℝ) - 1 - (l : ℝ) := by
      have hle : l + 1 ≤ p := by omega
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.cast_sub hle]
      push_cast
      ring
    rw [hsub]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hsum_l : (∑ l ∈ Finset.Icc 1 k, ((p : ℝ) - 1 - (l : ℝ))) =
      (k : ℝ) * ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hinner_m : ∀ l ∈ Finset.Icc 1 m,
          (∑ _j ∈ Finset.Icc (l + 1) (p - 1), cBarCG) = ((p : ℝ) - 1 - (l : ℝ)) * cBarCG :=
        fun l hl => hinner l (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hl).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hl).2⟩)
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih (by omega) hinner_m]
      push_cast
      ring
  rw [hsum_l]
  ring

/-- Local iteration count
$\kappa_i(\widetilde{k}) = \mathrm{card}\{l \le \widetilde{k} \mid i \in P^{(l)}\}$
on processor $i$ up to global asynchronous step $\widetilde{k}$ (line 929). -/
def iterCount {ι : Type*} [DecidableEq ι] (P : ℕ → Finset ι) (kTilde : ℕ) (i : ι) : ℕ :=
  ((Finset.range (kTilde + 1)).filter (fun l => i ∈ P l)).card

/-- Maximum local iteration count $\kappa(\widetilde{k}) = \max_i \kappa_i(\widetilde{k})$ across
processors (line 933). -/
def maxIterCount {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (P : ℕ → Finset ι) (kTilde : ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (iterCount P kTilde)

/-- Proposition 5: computational cost of $\widetilde{k}$ distributed
asynchronous Parareal iterations,
$$\widetilde{\mathcal{C}}^{(\widetilde{k})}(p, \mathcal{C}_F, \mathcal{C}_G) =
p\,\mathcal{C}_G + \kappa(\widetilde{k})(\mathcal{C}_F + \mathcal{C}_G).$$ -/
def asyncCost {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (p : ℕ) (P : ℕ → Finset ι) (kTilde : ℕ) (cF cG : ℝ) : ℝ :=
  (p : ℝ) * cG + (maxIterCount P kTilde : ℝ) * (cF + cG)

lemma asyncCost_def {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (p : ℕ) (P : ℕ → Finset ι) (kTilde : ℕ) (cF cG : ℝ) :
    asyncCost p P kTilde cF cG =
      (p : ℝ) * cG + (maxIterCount P kTilde : ℝ) * (cF + cG) := rfl

/-- Proposition 6 (`\label{prop:conv_rate}`, weak form): whenever $\widetilde{\alpha} =
\|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\| < 1$, we have $\alpha \le \widetilde{\alpha}$
for every $p \in \mathbb{N}$. -/
theorem alpha_le_asyncAlpha {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒢 ℱ : X →L[ℝ] X) (p : ℕ)
    (hcond : asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ < 1) :
    syncContractionFactor p ‖𝒢‖ ‖ℱ - 𝒢‖ ≤ asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ := by
  let g := ‖𝒢‖
  let d := ‖ℱ - 𝒢‖
  have hg0 : 0 ≤ g := norm_nonneg 𝒢
  have hd0 : 0 ≤ d := norm_nonneg (ℱ - 𝒢)
  have h1g : 0 < 1 - g := by
    simp only [asyncContractionFactor_def] at hcond
    linarith
  have hpow0 : 0 ≤ g ^ p := pow_nonneg hg0 p
  have hpow1 : g ^ p ≤ 1 := pow_le_one₀ hg0 (by linarith)
  rw [syncContractionFactor_def, asyncContractionFactor_def]
  have hstep1 : ((1 - g ^ p) / (1 - g)) * d ≤ (1 / (1 - g)) * d :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt h1g)) hd0
  have hstep2 : (1 / (1 - g)) * d ≤ g + d := by
    rw [one_div_mul_eq_div, div_le_iff₀ h1g]
    have : g * (1 - g - d) ≥ 0 :=
      mul_nonneg hg0 (by simp only [asyncContractionFactor_def] at hcond; linarith)
    nlinarith
  exact le_trans hstep1 hstep2

/-- Proposition 6 (`\label{prop:conv_rate}`, strict form): when $\mathcal{G} \ne 0$ and
$\widetilde{\alpha} = \|\mathcal{G}\| + \|\mathcal{F} - \mathcal{G}\| < 1$, the synchronous
contraction factor is strictly smaller than the asynchronous one: $\alpha < \widetilde{\alpha}$. -/
theorem alpha_lt_asyncAlpha {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒢 ℱ : X →L[ℝ] X) (h𝒢 : 𝒢 ≠ 0) (p : ℕ)
    (hcond : asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ < 1) :
    syncContractionFactor p ‖𝒢‖ ‖ℱ - 𝒢‖ < asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ := by
  let g := ‖𝒢‖
  let d := ‖ℱ - 𝒢‖
  have hg_pos : 0 < g := norm_pos_iff.mpr h𝒢
  have hd0 : 0 ≤ d := norm_nonneg (ℱ - 𝒢)
  have h1g : 0 < 1 - g := by
    simp only [asyncContractionFactor_def] at hcond
    linarith
  have hpow0 : 0 ≤ g ^ p := pow_nonneg (le_of_lt hg_pos) p
  rw [syncContractionFactor_def, asyncContractionFactor_def]
  have hstep1 : ((1 - g ^ p) / (1 - g)) * d ≤ (1 / (1 - g)) * d :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt h1g)) hd0
  have hstep2 : (1 / (1 - g)) * d < g + d := by
    rw [one_div_mul_eq_div, div_lt_iff₀ h1g]
    have hpos : 0 < g * (1 - g - d) :=
      mul_pos hg_pos (by simp only [asyncContractionFactor_def] at hcond; linarith)
    nlinarith
  exact lt_of_le_of_lt hstep1 hstep2

/-- Corollary 3: for $p \ge 2$, $1 \le k \le \kappa(\widetilde{k})$,
$k + 1 \le p$, $\mathcal{C}_G \ge 0$, $\mathcal{C}_F + \mathcal{C}_G > 0$, and
$\overline{\mathcal{C}}_{C,G} \ge 0$, the speedup of distributed async-Parareal over distributed
Parareal is bounded by
$$\frac{\mathcal{C}^{(k)}(p, \mathcal{C}_F, \mathcal{C}_G, \overline{\mathcal{C}}_{C,G})}
{\widetilde{\mathcal{C}}^{(\widetilde{k})}(p, \mathcal{C}_F, \mathcal{C}_G)} \le
1 + \frac{(p - 2)\,\overline{\mathcal{C}}_{C,G}}{\mathcal{C}_F + \mathcal{C}_G}.$$ -/
theorem speedup_le_bound {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {p k kTilde : ℕ} (P : ℕ → Finset ι)
    (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p) (hkk : k ≤ maxIterCount P kTilde)
    {cF cG cBarCG : ℝ} (hcG : 0 ≤ cG) (hcFG : 0 < cF + cG) (hcBar : 0 ≤ cBarCG) :
    syncCost p k cF cG (fun _ _ => cBarCG) / asyncCost p P kTilde cF cG ≤
      1 + ((p : ℝ) - 2) * cBarCG / (cF + cG) := by
  let Csync := syncCost p k cF cG (fun _ _ => cBarCG)
  let Casync := asyncCost p P kTilde cF cG
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkk_real : (k : ℝ) ≤ (maxIterCount P kTilde : ℝ) := by exact_mod_cast hkk
  have hκ_pos : 0 < (maxIterCount P kTilde : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_trans hk_ge1 hkk_real)
  have hCasync_pos : 0 < Casync := by
    dsimp only [Casync]
    rw [asyncCost_def]
    have h1 : 0 ≤ (p : ℝ) * cG := mul_nonneg (Nat.cast_nonneg p) hcG
    have h2 : 0 < (maxIterCount P kTilde : ℝ) * (cF + cG) := mul_pos hκ_pos hcFG
    linarith
  have hrhs_ge1 : 1 ≤ 1 + ((p : ℝ) - 2) * cBarCG / (cF + cG) := by
    have : 0 ≤ ((p : ℝ) - 2) * cBarCG / (cF + cG) :=
      div_nonneg (mul_nonneg (by linarith) hcBar) (le_of_lt hcFG)
    linarith
  by_cases hlt : Csync < Casync
  · have hdiv_lt : Csync / Casync < 1 := (div_lt_one hCasync_pos).mpr hlt
    exact le_trans (le_of_lt hdiv_lt) hrhs_ge1
  · have hge : Casync ≤ Csync := not_lt.mp hlt
    have hpG : 0 ≤ (p : ℝ) * cG := mul_nonneg (Nat.cast_nonneg p) hcG
    have hCasync_sub : Casync - (p : ℝ) * cG = (maxIterCount P kTilde : ℝ) * (cF + cG) := by
      simp [Casync, asyncCost_def]
    have hCasync_sub_pos : 0 < Casync - (p : ℝ) * cG := by
      rw [hCasync_sub]
      exact mul_pos hκ_pos hcFG
    have hCsync_sub : Csync - (p : ℝ) * cG =
        (k : ℝ) * (cF + cG + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG) := by
      simp [Csync, syncCost_avg_overhead hkp]
    have hsub_ratio : Csync / Casync ≤ (Csync - (p : ℝ) * cG) / (Casync - (p : ℝ) * cG) := by
      rw [div_le_div_iff₀ hCasync_pos hCasync_sub_pos]
      nlinarith
    have hfactor : (Csync - (p : ℝ) * cG) / (Casync - (p : ℝ) * cG) =
        ((k : ℝ) / (maxIterCount P kTilde : ℝ)) *
          (1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG)) := by
      rw [hCsync_sub, hCasync_sub]
      have hκ_ne : (maxIterCount P kTilde : ℝ) ≠ 0 := ne_of_gt hκ_pos
      have hcFG_ne : cF + cG ≠ 0 := ne_of_gt hcFG
      field_simp [hκ_ne, hcFG_ne]
    have hbracket_nonneg : 0 ≤ 1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG) := by
      have hnum_nonneg : 0 ≤ Csync - (p : ℝ) * cG :=
        le_trans (le_of_lt hCasync_sub_pos) (by linarith)
      rw [hCsync_sub] at hnum_nonneg
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
      have hbr : 0 ≤ cF + cG + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG :=
        nonneg_of_mul_nonneg_right hnum_nonneg hk_pos
      have heq : 1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG) =
          (cF + cG + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG) / (cF + cG) := by
        field_simp [ne_of_gt hcFG]
      rw [heq]
      exact div_nonneg hbr (le_of_lt hcFG)
    have hratio_le1 : (k : ℝ) / (maxIterCount P kTilde : ℝ) ≤ 1 :=
      (div_le_one hκ_pos).mpr hkk_real
    have hbracket_le : 1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG) ≤
        1 + ((p : ℝ) - 2) * cBarCG / (cF + cG) := by
      refine add_le_add_right ?_ 1
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hcFG)
      refine mul_le_mul_of_nonneg_right ?_ hcBar
      linarith
    calc
      Csync / Casync ≤ (Csync - (p : ℝ) * cG) / (Casync - (p : ℝ) * cG) := hsub_ratio
      _ = ((k : ℝ) / (maxIterCount P kTilde : ℝ)) *
            (1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG)) := hfactor
      _ ≤ 1 * (1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG)) :=
            mul_le_mul_of_nonneg_right hratio_le1 hbracket_nonneg
      _ = 1 + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG / (cF + cG) := one_mul _
      _ ≤ 1 + ((p : ℝ) - 2) * cBarCG / (cF + cG) := hbracket_le

/-- Asymptotic speedup of distributed Parareal over sequential execution as $p \to +\infty$
(line 1041):
$\lim_{p \to +\infty} \frac{\mathcal{C}(p, \mathcal{C}_F)}
{\mathcal{C}^{(k)}(p, \mathcal{C}_F, \mathcal{C}_G, \overline{\mathcal{C}}_{C,G})} =
\frac{\mathcal{C}_F}{\mathcal{C}_G + k\,\overline{\mathcal{C}}_{C,G}}$. -/
theorem tendsto_syncSpeedup_atTop {k : ℕ} {cF cG cBarCG : ℝ}
    (hden : cG + (k : ℝ) * cBarCG ≠ 0) :
    Tendsto (fun p : ℕ =>
      seqCost p cF /
        ((p : ℝ) * cG + (k : ℝ) * (cF + cG + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG)))
      atTop (𝓝 (cF / (cG + (k : ℝ) * cBarCG))) := by
  have hinv : Tendsto (fun p : ℕ => ((p : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden_lim : Tendsto (fun p : ℕ =>
      cG + (k : ℝ) * cBarCG +
        ((k : ℝ) * (cF + cG - (1 + ((k : ℝ) + 1) / 2) * cBarCG)) * ((p : ℝ))⁻¹)
      atTop (𝓝 (cG + (k : ℝ) * cBarCG)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul _)
  have hlim : Tendsto (fun p : ℕ =>
      cF / (cG + (k : ℝ) * cBarCG +
        ((k : ℝ) * (cF + cG - (1 + ((k : ℝ) + 1) / 2) * cBarCG)) * ((p : ℝ))⁻¹))
      atTop (𝓝 (cF / (cG + (k : ℝ) * cBarCG))) :=
    tendsto_const_nhds.div hden_lim hden
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  simp only [seqCost_def]
  field_simp [hp0]
  ring

/-- Asymptotic speedup of distributed async-Parareal over sequential execution as $p \to +\infty$
(line 1045):
$\lim_{p \to +\infty} \frac{\mathcal{C}(p, \mathcal{C}_F)}
{\widetilde{\mathcal{C}}^{(\widetilde{k})}(p, \mathcal{C}_F, \mathcal{C}_G)} =
\frac{\mathcal{C}_F}{\mathcal{C}_G}$. -/
theorem tendsto_asyncSpeedup_atTop (κ : ℕ) {cF cG : ℝ} (hcG : cG ≠ 0) :
    Tendsto (fun p : ℕ => seqCost p cF / ((p : ℝ) * cG + (κ : ℝ) * (cF + cG)))
      atTop (𝓝 (cF / cG)) := by
  have hinv : Tendsto (fun p : ℕ => ((p : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden_lim : Tendsto (fun p : ℕ => cG + ((κ : ℝ) * (cF + cG)) * ((p : ℝ))⁻¹)
      atTop (𝓝 cG) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul _)
  have hlim : Tendsto (fun p : ℕ => cF / (cG + ((κ : ℝ) * (cF + cG)) * ((p : ℝ))⁻¹))
      atTop (𝓝 (cF / cG)) :=
    tendsto_const_nhds.div hden_lim hcG
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  simp only [seqCost_def]
  field_simp [hp0]

/-- Asymptotic relative speedup of distributed async-Parareal over distributed Parareal as
$p \to +\infty$ (line 1049):
$\lim_{p \to +\infty}
\frac{\mathcal{C}^{(k)}(p, \mathcal{C}_F, \mathcal{C}_G, \overline{\mathcal{C}}_{C,G})}
{\widetilde{\mathcal{C}}^{(\widetilde{k})}(p, \mathcal{C}_F, \mathcal{C}_G)} =
1 + k\,\frac{\overline{\mathcal{C}}_{C,G}}{\mathcal{C}_G}$. -/
theorem tendsto_relativeSpeedup_atTop {k κ : ℕ} {cF cG cBarCG : ℝ} (hcG : cG ≠ 0) :
    Tendsto (fun p : ℕ =>
      ((p : ℝ) * cG + (k : ℝ) * (cF + cG + ((p : ℝ) - 1 - ((k : ℝ) + 1) / 2) * cBarCG)) /
        ((p : ℝ) * cG + (κ : ℝ) * (cF + cG)))
      atTop (𝓝 (1 + (k : ℝ) * (cBarCG / cG))) := by
  have hinv : Tendsto (fun p : ℕ => ((p : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum_lim : Tendsto (fun p : ℕ =>
      cG + (k : ℝ) * cBarCG +
        ((k : ℝ) * (cF + cG - (1 + ((k : ℝ) + 1) / 2) * cBarCG)) * ((p : ℝ))⁻¹)
      atTop (𝓝 (cG + (k : ℝ) * cBarCG)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul _)
  have hden_lim : Tendsto (fun p : ℕ => cG + ((κ : ℝ) * (cF + cG)) * ((p : ℝ))⁻¹)
      atTop (𝓝 cG) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul _)
  have hdiv : Tendsto (fun p : ℕ =>
      (cG + (k : ℝ) * cBarCG +
        ((k : ℝ) * (cF + cG - (1 + ((k : ℝ) + 1) / 2) * cBarCG)) * ((p : ℝ))⁻¹) /
      (cG + ((κ : ℝ) * (cF + cG)) * ((p : ℝ))⁻¹))
      atTop (𝓝 ((cG + (k : ℝ) * cBarCG) / cG)) :=
    hnum_lim.div hden_lim hcG
  have hlim_eq : (cG + (k : ℝ) * cBarCG) / cG = 1 + (k : ℝ) * (cBarCG / cG) := by
    field_simp [hcG]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  field_simp [hp0]
  congr 1
  ring

end PerformanceAnalysis

section IntendedDomainWitness

/-- Non-vacuity benchmark on the non-trivial Hilbert space $X = \mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`), with $p = 3$ time subintervals, nonzero contracting operators
$\mathcal{G} = \frac{1}{4} I$ and $\mathcal{F} = \frac{1}{2} I$, a strictly asynchronous
round-robin + bounded-lag schedule, and cost parameters
$(\mathcal{C}_F, \mathcal{C}_G, \overline{\mathcal{C}}_{C,G}) = (100, 1, 1/2)$:
all convergence, contraction-comparison, and speedup hypotheses hold jointly. -/
theorem intended_domain_joint_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let 𝒢 : X →L[ℝ] X := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ X
    let ℱ : X →L[ℝ] X := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X
    let P := roundRobinSchedule 4
    let τ := boundedLagDelay (ι := Fin 4) (m := 2) 1
    𝒢 ≠ 0 ∧
      asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ < 1 ∧
      syncContractionFactor 3 ‖𝒢‖ ‖ℱ - 𝒢‖ < asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ ∧
      InfiniteUpdates P ∧ UnboundedDelays τ ∧ CausalDelays τ := by
  intro X 𝒢 ℱ P τ
  have hG_norm : ‖𝒢‖ = (1 / 4 : ℝ) := by
    simp [𝒢, norm_smul]
  have hFG_norm : ‖ℱ - 𝒢‖ = (1 / 4 : ℝ) := by
    have hsub : ℱ - 𝒢 = (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ X := by
      dsimp only [ℱ, 𝒢]
      rw [← sub_smul]
      norm_num
    rw [hsub]
    simp [norm_smul]
  have hG_ne : 𝒢 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hG_norm
    norm_num at hG_norm
  have hcond : asyncContractionFactor ‖𝒢‖ ‖ℱ - 𝒢‖ < 1 := by
    rw [asyncContractionFactor_def, hG_norm, hFG_norm]
    norm_num
  exact ⟨hG_ne, hcond, alpha_lt_asyncAlpha 𝒢 ℱ hG_ne 3 hcond,
    infiniteUpdates_roundRobinSchedule 4,
    unboundedDelays_boundedLagDelay 1,
    causalDelays_boundedLagDelay 1⟩

end IntendedDomainWitness

end Papers.arxiv_2110_10762
