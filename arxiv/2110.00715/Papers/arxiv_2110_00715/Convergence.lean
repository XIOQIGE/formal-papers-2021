module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, Yunmei Chen, Xiaojing Ye,
   Qingchao Zhang, "An Optimization-Based Meta-Learning Model for MRI Reconstruction with
   Diverse Dataset", arXiv:2110.00715 (v1), https://arxiv.org/abs/2110.00715. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00715.Model
public import Papers.arxiv_2110_00715.SmoothGrad
public import Papers.arxiv_2110_00715.ClarkeSubdiff
public import Papers.arxiv_2110_00715.Algorithm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Global Subsequential Clarke Stationarity and Intended-Domain MRI Witness

This module proves global subsequential convergence of the adaptive-smoothing two-candidate
unrolled optimization algorithm to Clarke stationary points of the nonconvex nonsmooth
variational objective $\phi(x) = f(x) + \kappa r(x)$, together with a concrete two-dimensional
nonconvex nonsmooth MRI reconstruction witness, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_00715.Alg1Reduces`, `Papers.arxiv_2110_00715.alg1Seq_eps_eq_pow_count`,
  `Papers.arxiv_2110_00715.alg1Seq_infinite_reduces`,
  `Papers.arxiv_2110_00715.alg1ReductionIdx`: the smoothing-reduction predicate, exact
  geometric decay $\varepsilon_t = \varepsilon_0 \gamma^{\mathrm{count}(t)}$, proof that
  infinitely many smoothing reductions occur, and the strictly increasing reduction-index
  subsequence $\{t_l\}$ with $\varepsilon_{t_l} = \varepsilon_0 \gamma^l \to 0$ and
  $\nabla \phi_{\varepsilon_{t_l}}(x_{t_l + 1}) \to 0$.
- `Papers.arxiv_2110_00715.tendsto_infDist_clarkeGradSubdiff_of_tendsto`,
  `Papers.arxiv_2110_00715.zero_mem_clarkeGradSubdiff_of_tendsto_smoothedGrad`: general
  real Hilbert-space limit theorem establishing
  $\mathrm{dist}(\nabla \phi_{\varepsilon_p}(u_p), \partial \phi(\hat{x})) \to 0$ and Clarke
  stationarity $0 \in \partial \phi(\hat{x})$ without finite-dimensionality assumptions and
  handling active indices $j \in I_0(\hat{x})$ directly via $\|h_{\varepsilon_p, j}(u_p)\| \le 1$.
- `Papers.arxiv_2110_00715.alg1Seq_isBounded`, `Papers.arxiv_2110_00715.theorem_a6`,
  `Papers.arxiv_2110_00715.theorem_a6_sigmoid`: boundedness of the full iterate sequence,
  existence of accumulation points of $\{x_{t_l + 1}\}$, and Clarke stationarity of every
  accumulation point (including the sigmoid-weighted model $\kappa = \sigma(\omega)$).
- `Papers.arxiv_2110_00715.mriWitnessTarget`,
  `Papers.arxiv_2110_00715.mriWitnessFidelity`,
  `Papers.arxiv_2110_00715.mriWitnessFeatures`,
  `Papers.arxiv_2110_00715.theorem_a6_intended_domain_witness`: concrete two-dimensional
  nonconvex nonsmooth MRI reconstruction instance jointly satisfying all standing assumptions
  and unconditionally instantiating `theorem_a6_sigmoid`.

## Source correspondence

Formalizes the main convergence theorem from `arXiv:2110.00715v1`
(`template.tex`):
- Appendix A, Theorem `theorem a6` and its proof (lines 1242–1283), including infinitely many
  Step 15 reductions along Algorithm 1 (`alg:lda`, with $\varepsilon_{\mathrm{tol}} = 0$,
  $T = \infty$), boundedness of iterates, existence of accumulation points, distance convergence
  $\mathrm{dist}(\nabla \phi_{\varepsilon_p}(x_{p+1}), \partial \phi(\hat{x})) \to 0$ (line
  1280), and Clarke stationarity $0 \in \partial \phi(\hat{x})$ (line 1282), repairing the
  active-index $I_0$ limit step by retaining the bounded smoothed directions
  $w_{j,p} = h_{\varepsilon_p, j}(x_{p+1})$ with $\|w_{j,p}\| \le 1$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_00715

/-! ### 1. Smoothing-reduction criterion and infinitely many reduction steps -/

section ReductionSubsequence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section BasicReduction

variable [SeminormedAddCommGroup F]

/-- Predicate asserting that iteration `t` of `alg1Seq` triggers the smoothing-parameter
reduction criterion $\|\nabla \phi_{\varepsilon_t}(x_{t+1})\| < \sigma \gamma \varepsilon_t$. -/
def Alg1Reduces {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) (t : ℕ) : Prop :=
  let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
  ‖gradient (smoothedObj f g κ (s t).2) (s (t + 1)).1‖ < σ * γ * (s t).2

/-- Definitional unfolding of `Alg1Reduces`. -/
theorem alg1Reduces_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) :
    Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ = fun t ↦
      let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
      ‖gradient (smoothedObj f g κ (s t).2) (s (t + 1)).1‖ < σ * γ * (s t).2 := rfl

/-- Characterization of `Alg1Reduces`. -/
@[simp, grind =]
theorem alg1Reduces_iff {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) (t : ℕ) :
    Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t ↔
      let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
      ‖gradient (smoothedObj f g κ (s t).2) (s (t + 1)).1‖ < σ * γ * (s t).2 := Iff.rfl

/-- Exact formula for the adaptive smoothing parameter at step `t`:
$\varepsilon_t = \varepsilon_0 \gamma^{\mathrm{count}(\mathrm{Alg1Reduces}, t)}$. -/
theorem alg1Seq_eps_eq_pow_count {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ)
    [DecidablePred (Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀)] (t : ℕ) :
    (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2 =
      ε₀ * γ ^ Nat.count (Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [alg1Seq_succ, alg1Step_snd, Nat.count_succ]
    by_cases hred : Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t
    · have hlt : ‖gradient (smoothedObj f g κ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2)
          (alg1InnerNext f g κ a ρ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2
            (α_init t) (τ t) (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).1)‖ <
          σ * γ * (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2 := hred
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hred).elim), ih, pow_succ]
      ring
    · have hnot : ¬ ‖gradient (smoothedObj f g κ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2)
          (alg1InnerNext f g κ a ρ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2
            (α_init t) (τ t) (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).1)‖ <
          σ * γ * (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2 := hred
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hred h).elim), add_zero, ih]

/-- The `l`-th iteration index at which `alg1Seq` satisfies the smoothing-reduction criterion. -/
noncomputable def alg1ReductionIdx {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) (l : ℕ) : ℕ :=
  Nat.nth (Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀) l

/-- Definitional unfolding of `alg1ReductionIdx`. -/
theorem alg1ReductionIdx_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) :
    alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀ =
      Nat.nth (Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀) := rfl

/-- When infinitely many reductions occur, `alg1ReductionIdx` is strictly increasing. -/
theorem alg1ReductionIdx_strictMono {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ γ σ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t }) :
    StrictMono (alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀) :=
  Nat.nth_strictMono hinf

/-- Every index selected by `alg1ReductionIdx` satisfies `Alg1Reduces` when infinitely many
reductions occur. -/
theorem alg1Reduces_alg1ReductionIdx {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ γ σ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t }) (l : ℕ) :
    Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀
      (alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀ l) :=
  Nat.nth_mem_of_infinite hinf l

/-- At the `l`-th reduction index $t_l$, the smoothing parameter equals
$\varepsilon_0 \gamma^l$. -/
theorem alg1Seq_eps_at_reductionIdx {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ γ σ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t }) (l : ℕ) :
    (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
      (alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀ l)).2 = ε₀ * γ ^ l := by
  classical
  rw [alg1Seq_eps_eq_pow_count, alg1ReductionIdx_def, Nat.count_nth_of_infinite hinf l]

/-- At the `l`-th reduction index $t_l$, the smoothed gradient norm at $x_{t_l + 1}$ is strictly
less than $\sigma \varepsilon_0 \gamma^{l+1}$. -/
theorem alg1Seq_norm_gradient_at_reductionIdx {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ γ σ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t }) (l : ℕ) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    let tIdx := alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀
    ‖gradient (smoothedObj f g κ (s (tIdx l)).2) (s (tIdx l + 1)).1‖ <
      σ * ε₀ * γ ^ (l + 1) := by
  intro s tIdx
  have hred : ‖gradient (smoothedObj f g κ (s (tIdx l)).2) (s (tIdx l + 1)).1‖ <
      σ * γ * (s (tIdx l)).2 :=
    alg1Reduces_alg1ReductionIdx hinf l
  have heps : (s (tIdx l)).2 = ε₀ * γ ^ l := alg1Seq_eps_at_reductionIdx hinf l
  calc
    ‖gradient (smoothedObj f g κ (s (tIdx l)).2) (s (tIdx l + 1)).1‖
      < σ * γ * (s (tIdx l)).2 := hred
    _ = σ * ε₀ * γ ^ (l + 1) := by rw [heps, pow_succ']; ring

/-- Along the reduction subsequence $\{t_l\}$, the smoothing parameter $\varepsilon_{t_l}$
converges to `0` when $0 \le \gamma < 1$. -/
theorem tendsto_alg1Seq_eps_at_reductionIdx {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ γ σ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t })
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto
      (fun l : ℕ ↦ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
        (alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀ l)).2)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun l : ℕ ↦ ε₀ * γ ^ l) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul ε₀
  exact hpow.congr fun l ↦ (alg1Seq_eps_at_reductionIdx hinf l).symm

/-- Along the reduction subsequence $\{t_l\}$, the smoothed gradient
$\nabla \phi_{\varepsilon_{t_l}}(x_{t_l + 1})$ converges to `0` when $0 \le \gamma < 1$. -/
theorem tendsto_alg1Seq_gradient_at_reductionIdx {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ γ σ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t })
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    let tIdx := alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀
    Tendsto (fun l : ℕ ↦ gradient (smoothedObj f g κ (s (tIdx l)).2) (s (tIdx l + 1)).1)
      atTop (𝓝 0) := by
  intro s tIdx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Tendsto (fun l : ℕ ↦ σ * ε₀ * γ ^ (l + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ ↦ (σ * ε₀ * γ) * γ ^ l) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul (σ * ε₀ * γ)
    exact h1.congr fun l ↦ by rw [pow_succ']; ring
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun l ↦ (alg1Seq_norm_gradient_at_reductionIdx hinf l).le) hbound

end BasicReduction

/-- Under the standing smoothness and lower-boundedness assumptions, `alg1Seq` triggers the
smoothing-reduction criterion infinitely often. -/
theorem alg1Seq_infinite_reduces [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g M κ a ρ γ σ α_min φStar : ℝ}
    {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hκ : 0 ≤ κ) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hαmin : 0 < α_min) (hα_init : ∀ t : ℕ, α_min ≤ α_init t)
    (hlow : ∀ z : E, φStar ≤ totalObj f g κ z) :
    Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t } := by
  by_contra hnot
  have hfin : { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t }.Finite :=
    Set.not_infinite.1 hnot
  obtain ⟨N, hN⟩ := hfin.bddAbove
  let T₀ : ℕ := N + 1
  have hno_red : ∀ t : ℕ, T₀ ≤ t → ¬ Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t := by
    intro t ht hred
    have hle : t ≤ N := hN hred
    omega
  let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
  let εStar : ℝ := (s T₀).2
  have hεStar : 0 < εStar := alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 T₀
  let xFix := alg1FixedEpsSeq f g κ a ρ εStar
    (fun k ↦ α_init (T₀ + k)) (fun k ↦ τ (T₀ + k)) (s T₀).1
  have htail : ∀ k : ℕ, (s (T₀ + k)).1 = xFix k ∧ (s (T₀ + k)).2 = εStar := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hidx : T₀ + (k + 1) = (T₀ + k) + 1 := by omega
      have hfst : (s ((T₀ + k) + 1)).1 = xFix (k + 1) := by
        dsimp only [s, xFix]
        rw [alg1Seq_succ, alg1Step_fst, alg1FixedEpsSeq_succ]
        exact congr_arg₂ (fun ε x ↦ alg1InnerNext f g κ a ρ ε (α_init (T₀ + k)) (τ (T₀ + k)) x)
          ih.2 ih.1
      have hsnd : (s ((T₀ + k) + 1)).2 = εStar := by
        dsimp only [s]
        rw [alg1Seq_succ, alg1Step_snd]
        have hnr : ¬ Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ (T₀ + k) :=
          hno_red (T₀ + k) (Nat.le_add_right T₀ k)
        have hnot :
            ¬ ‖gradient (smoothedObj f g κ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ (T₀ + k)).2)
              (alg1InnerNext f g κ a ρ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ (T₀ + k)).2
                (α_init (T₀ + k)) (τ (T₀ + k))
                (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ (T₀ + k)).1)‖ <
              σ * γ * (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ (T₀ + k)).2 := hnr
        exact (ite_eq_right_iff.mpr fun hlt ↦ (hnot hlt).elim).trans ih.2
      rw [hidx]
      exact ⟨hfst, hsnd⟩
  have htend := alg1FixedEpsSeq_tendsto_zero (τ := fun k ↦ τ (T₀ + k)) (x₀ := (s T₀).1)
    hf hLf hg hLg hM hM0 hκ hεStar ha hρ0 hρ1 hαmin (fun k ↦ hα_init (T₀ + k)) hlow
  have hthresh : 0 < σ * γ * εStar := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (htend.eventually (Iio_mem_nhds hthresh))
  have hlt : ‖gradient (smoothedObj f g κ εStar) (xFix (K + 1))‖ < σ * γ * εStar :=
    hK (K + 1) (Nat.le_succ K)
  have hredK : Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ (T₀ + K) := by
    rw [alg1Reduces_iff]
    have h1 : (s (T₀ + K)).2 = εStar := (htail K).2
    have h2 : (s (T₀ + K + 1)).1 = xFix (K + 1) := by
      have heq : T₀ + K + 1 = T₀ + (K + 1) := by omega
      rw [heq]
      exact (htail (K + 1)).1
    change ‖gradient (smoothedObj f g κ (s (T₀ + K)).2) (s (T₀ + K + 1)).1‖ <
      σ * γ * (s (T₀ + K)).2
    rw [h1, h2]
    exact hlt
  exact hno_red (T₀ + K) (Nat.le_add_right T₀ K) hredK

end ReductionSubsequence

/-! ### 2. General Hilbert-space Clarke stationarity limit theorem -/

section HilbertClarkeLimit

/-- Helper: finite sums of sequences tending to `0` in a normed group tend to `0`. -/
private lemma tendsto_sum_zero {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {v : ι → ℕ → E} (hv : ∀ i ∈ s, Tendsto (v i) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ ↦ ∑ i ∈ s, v i p) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hv a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- General real Hilbert-space distance-convergence theorem: as $u_p \to \hat{x}$ and
$\varepsilon_p \to 0^+$, the distance from $\nabla \phi_{\varepsilon_p}(u_p)$ to the Clarke
subdifferential $\partial \phi(\hat{x})$ converges to `0`. -/
theorem tendsto_infDist_clarkeGradSubdiff_of_tendsto
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (κ : ℝ) {u : ℕ → E} {ε : ℕ → ℝ} {xHat : E}
    (hε_pos : ∀ p : ℕ, 0 < ε p) (hu : Tendsto u atTop (𝓝 xHat)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto
      (fun p : ℕ ↦ Metric.infDist (gradient (smoothedObj f g κ (ε p)) (u p))
        (VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) xHat))
      atTop (𝓝 0) := by
  let w : ℕ → Fin m → F := fun p j ↦ smoothedFeatureDir (g j) (ε p) (u p)
  let ξ : ℕ → E := fun p ↦
    gradient f xHat +
      κ • (∑ j ∈ zeroFeatureIdx g xHat, (fderiv ℝ (g j) xHat).adjoint (w p j) +
        ∑ j ∈ nonzeroFeatureIdx g xHat,
          (fderiv ℝ (g j) xHat).adjoint (‖g j xHat‖⁻¹ • g j xHat))
  have hξ_mem : ∀ p : ℕ, ξ p ∈ VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) xHat :=
    fun p ↦ mem_clarkeGradSubdiff_totalObj_of_norm_le_one
      (hasStrictFDerivAt_of_lipschitz_gradient hf hLf xHat)
      (fun j ↦ hasStrictFDerivAt_of_lipschitz_fderiv (hg j) (hLg j) xHat) κ
      (fun j _ ↦ norm_smoothedFeatureDir_le_one (g j) (hε_pos p) (u p))
  have hu_norm : Tendsto (fun p : ℕ ↦ ‖u p - xHat‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hu
  have hf_diff : Tendsto (fun p : ℕ ↦ gradient f (u p) - gradient f xHat) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul : Tendsto (fun p : ℕ ↦ max L_f 0 * ‖u p - xHat‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu_norm.const_mul (max L_f 0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hmul
    exact (hLf (u p) xHat).trans (mul_le_mul_of_nonneg_right (le_max_left L_f 0) (norm_nonneg _))
  have hadj_diff : ∀ j : Fin m,
      Tendsto (fun p : ℕ ↦
        (fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat).adjoint (w p j)) atTop (𝓝 0) := by
    intro j
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul : Tendsto (fun p : ℕ ↦ max L_g 0 * ‖u p - xHat‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu_norm.const_mul (max L_g 0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hmul
    calc
      ‖(fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat).adjoint (w p j)‖
        ≤ ‖(fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat).adjoint‖ * ‖w p j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat‖ * ‖w p j‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_smoothedFeatureDir_le_one (g j) (hε_pos p) (u p))
            (norm_nonneg _)
      _ = ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat‖ := mul_one _
      _ ≤ max L_g 0 * ‖u p - xHat‖ :=
          (hLg j (u p) xHat).trans
            (mul_le_mul_of_nonneg_right (le_max_left L_g 0) (norm_nonneg _))
  have hsum0 :
      Tendsto (fun p : ℕ ↦ ∑ j ∈ zeroFeatureIdx g xHat,
        ((fderiv ℝ (g j) (u p)).adjoint (w p j) - (fderiv ℝ (g j) xHat).adjoint (w p j)))
        atTop (𝓝 0) := by
    refine tendsto_sum_zero (zeroFeatureIdx g xHat) fun j _ ↦ ?_
    exact (hadj_diff j).congr fun p ↦ by rw [map_sub, sub_apply]
  have hsum1 :
      Tendsto (fun p : ℕ ↦ ∑ j ∈ nonzeroFeatureIdx g xHat,
        ((fderiv ℝ (g j) (u p)).adjoint (w p j) -
          (fderiv ℝ (g j) xHat).adjoint (‖g j xHat‖⁻¹ • g j xHat)))
        atTop (𝓝 0) := by
    refine tendsto_sum_zero (nonzeroFeatureIdx g xHat) fun j hj ↦ ?_
    have hdir : Tendsto (fun p : ℕ ↦ w p j - ‖g j xHat‖⁻¹ • g j xHat) atTop (𝓝 0) := by
      have ht := tendsto_smoothedFeatureDir_of_ne_zero (hg j xHat).continuousAt
        (mem_nonzeroFeatureIdx_iff.1 hj) hu hε
      simpa only [sub_self] using ht.sub_const (‖g j xHat‖⁻¹ • g j xHat)
    have hterm2 :
        Tendsto (fun p : ℕ ↦
          (fderiv ℝ (g j) xHat).adjoint (w p j - ‖g j xHat‖⁻¹ • g j xHat)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((fderiv ℝ (g j) xHat).adjoint.continuous.tendsto 0).comp hdir
    have hadd :
        Tendsto (fun p : ℕ ↦
          (fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xHat).adjoint (w p j) +
            (fderiv ℝ (g j) xHat).adjoint (w p j - ‖g j xHat‖⁻¹ • g j xHat)) atTop (𝓝 0) := by
      simpa only [add_zero] using (hadj_diff j).add hterm2
    refine hadd.congr fun p ↦ ?_
    rw [map_sub, sub_apply, map_sub]
    abel
  have hdiff :
      Tendsto (fun p : ℕ ↦ gradient (smoothedObj f g κ (ε p)) (u p) - ξ p) atTop (𝓝 0) := by
    have htot :
        Tendsto (fun p : ℕ ↦
          (gradient f (u p) - gradient f xHat) +
            κ • (∑ j ∈ zeroFeatureIdx g xHat,
                ((fderiv ℝ (g j) (u p)).adjoint (w p j) -
                  (fderiv ℝ (g j) xHat).adjoint (w p j)) +
              ∑ j ∈ nonzeroFeatureIdx g xHat,
                ((fderiv ℝ (g j) (u p)).adjoint (w p j) -
                  (fderiv ℝ (g j) xHat).adjoint (‖g j xHat‖⁻¹ • g j xHat))))
          atTop (𝓝 0) := by
      simpa only [add_zero, smul_zero] using hf_diff.add ((hsum0.add hsum1).const_smul κ)
    refine htot.congr fun p ↦ ?_
    rw [gradient_smoothedObj_eq_sum (hf (u p)) (fun j ↦ hg j (u p)) κ (hε_pos p)]
    rw [← sum_zeroFeatureIdx_add_nonzeroFeatureIdx g xHat
      (fun j ↦ (fderiv ℝ (g j) (u p)).adjoint (w p j))]
    simp only [ξ, Finset.sum_sub_distrib, smul_add, smul_sub]
    abel
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun p ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.1 hdiff)
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (hξ_mem p)

/-- General real Hilbert-space Clarke stationarity theorem: if $u_p \to \hat{x}$,
$\varepsilon_p \to 0^+$, and $\nabla \phi_{\varepsilon_p}(u_p) \to 0$, then
$0 \in \partial \phi(\hat{x})$. -/
theorem zero_mem_clarkeGradSubdiff_of_tendsto_smoothedGrad
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (κ : ℝ) {u : ℕ → E} {ε : ℕ → ℝ} {xHat : E}
    (hε_pos : ∀ p : ℕ, 0 < ε p) (hu : Tendsto u atTop (𝓝 xHat)) (hε : Tendsto ε atTop (𝓝 0))
    (hgrad : Tendsto (fun p : ℕ ↦ gradient (smoothedObj f g κ (ε p)) (u p)) atTop (𝓝 0)) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) xHat := by
  let S : Set E := VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) xHat
  have hdist : Tendsto (fun p : ℕ ↦ Metric.infDist (gradient (smoothedObj f g κ (ε p)) (u p)) S)
      atTop (𝓝 0) :=
    tendsto_infDist_clarkeGradSubdiff_of_tendsto hf hLf hg hLg κ hε_pos hu hε
  have hcont :
      Tendsto (fun p : ℕ ↦ Metric.infDist (gradient (smoothedObj f g κ (ε p)) (u p)) S)
        atTop (𝓝 (Metric.infDist (0 : E) S)) :=
    ((Metric.continuous_infDist_pt S).tendsto 0).comp hgrad
  have hzero : Metric.infDist (0 : E) S = 0 := tendsto_nhds_unique hcont hdist
  have hne : S.Nonempty :=
    ⟨_, mem_clarkeGradSubdiff_totalObj_of_zero
      (hasStrictFDerivAt_of_lipschitz_gradient hf hLf xHat)
      (fun j ↦ hasStrictFDerivAt_of_lipschitz_fderiv (hg j) (hLg j) xHat) κ⟩
  have hclosed : IsClosed S :=
    VariationalAnalysis.isClosed_clarkeGradSubdiff (totalObj f g κ) xHat
  exact (hclosed.mem_iff_infDist_zero hne).2 hzero

end HilbertClarkeLimit

/-! ### 3. Main global subsequential convergence theorem -/

section MainConvergence

/-- Under coercivity of $\phi$ and the standing smoothness assumptions, the entire iterate
sequence generated by `alg1Seq` is bounded in norm. -/
theorem alg1Seq_isBounded {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g M κ a ρ γ σ : ℝ}
    {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x : E ↦ (totalObj f g κ x : EReal)))
    (hκ : 0 ≤ κ) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε₀ : 0 < ε₀) (hα : ∀ t : ℕ, 0 < α_init t) :
    Bornology.IsBounded
      (Set.range fun t : ℕ ↦ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).1) := by
  let c : ℝ := smoothedObj f g κ ε₀ x₀ + κ * (m : ℝ) * ε₀
  refine (isBounded_sublevel_of_isCoercive hcoer c).subset ?_
  rintro _ ⟨t, rfl⟩
  exact alg1Seq_totalObj_le_init (σ := σ) (τ := τ) (x₀ := x₀)
    hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1 hε₀ hγ0 hγ1 hα t

/-- Global subsequential convergence of the adaptive-smoothing two-candidate algorithm on a
finite-dimensional Euclidean domain: infinitely many smoothing reductions occur, the reduction
subsequence $\{x_{t_l + 1}\}$ admits at least one accumulation point, and every accumulation
point is a Clarke stationary point of $\phi = f + \kappa r$. -/
theorem theorem_a6 {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g M κ a ρ γ σ α_min : ℝ}
    {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive (fun x : E ↦ (totalObj f g κ x : EReal)))
    (hκ : 0 ≤ κ) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hαmin : 0 < α_min) (hα_init : ∀ t : ℕ, α_min ≤ α_init t) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    let tIdx := alg1ReductionIdx f g κ a ρ γ σ α_init τ x₀ ε₀
    Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t } ∧
      (∃ xHat : E, MapClusterPt xHat atTop (fun l : ℕ ↦ (s (tIdx l + 1)).1)) ∧
      (∀ xHat : E, MapClusterPt xHat atTop (fun l : ℕ ↦ (s (tIdx l + 1)).1) →
        (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) xHat) := by
  intro s tIdx
  have hcont : Continuous (totalObj f g κ) :=
    continuous_totalObj hf.continuous (fun j ↦ (hg j).continuous) κ
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_of_continuous_isCoercive hcont hcoer
  have hlow : ∀ z : E, totalObj f g κ xStar ≤ totalObj f g κ z :=
    fun z ↦ hxStar (Set.mem_univ z)
  have hinf : Set.Infinite { t : ℕ | Alg1Reduces f g κ a ρ γ σ α_init τ x₀ ε₀ t } :=
    alg1Seq_infinite_reduces hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1 hγ0 hσ hε₀ hαmin hα_init hlow
  refine ⟨hinf, ?_, ?_⟩
  · have hbdd := alg1Seq_isBounded (σ := σ) (τ := τ) (x₀ := x₀)
      hf hLf hg hLg hM hM0 hcoer hκ ha hρ0 hρ1 hγ0 hγ1 hε₀
      (fun t ↦ hαmin.trans_le (hα_init t))
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hbdd
    have hmem : ∀ l : ℕ, (s (tIdx l + 1)).1 ∈ Metric.closedBall (0 : E) R :=
      fun l ↦ hR ⟨tIdx l + 1, rfl⟩
    obtain ⟨xHat, _, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_closedBall (0 : E) R).tendsto_subseq hmem
    refine ⟨xHat, ?_⟩
    have hcl : MapClusterPt xHat (Filter.map ψ atTop) (fun l : ℕ ↦ (s (tIdx l + 1)).1) :=
      mapClusterPt_comp.1 hψ_tend.mapClusterPt
    exact ClusterPt.mono hcl (Filter.map_mono hψ_mono.tendsto_atTop)
  · intro xHat hxHat
    obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hxHat.tendsto_subseq
    let u : ℕ → E := fun p ↦ (s (tIdx (ψ p) + 1)).1
    let ε : ℕ → ℝ := fun p ↦ (s (tIdx (ψ p))).2
    have hε_pos : ∀ p : ℕ, 0 < ε p := fun p ↦
      alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 (tIdx (ψ p))
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      (tendsto_alg1Seq_eps_at_reductionIdx hinf hγ0.le hγ1).comp hψ_mono.tendsto_atTop
    have hgrad_tend :
        Tendsto (fun p : ℕ ↦ gradient (smoothedObj f g κ (ε p)) (u p)) atTop (𝓝 0) :=
      (tendsto_alg1Seq_gradient_at_reductionIdx hinf hγ0.le hγ1).comp hψ_mono.tendsto_atTop
    exact zero_mem_clarkeGradSubdiff_of_tendsto_smoothedGrad
      hf hLf hg hLg κ hε_pos hψ_tend hε_tend hgrad_tend

/-- Specialization of `theorem_a6` to the sigmoid-weighted meta-learning regularizer weight
$\kappa = \sigma(\omega) > 0$. -/
theorem theorem_a6_sigmoid {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g M ω a ρ γ σ α_min : ℝ}
    {α_init τ : ℕ → ℝ} {x₀ : E} {ε₀ : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hcoer : VariationalAnalysis.IsCoercive
      (fun x : E ↦ (totalObj f g (Real.sigmoid ω) x : EReal)))
    (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hαmin : 0 < α_min) (hα_init : ∀ t : ℕ, α_min ≤ α_init t) :
    let s := alg1Seq f g (Real.sigmoid ω) a ρ γ σ α_init τ x₀ ε₀
    let tIdx := alg1ReductionIdx f g (Real.sigmoid ω) a ρ γ σ α_init τ x₀ ε₀
    Set.Infinite { t : ℕ | Alg1Reduces f g (Real.sigmoid ω) a ρ γ σ α_init τ x₀ ε₀ t } ∧
      (∃ xHat : E, MapClusterPt xHat atTop (fun l : ℕ ↦ (s (tIdx l + 1)).1)) ∧
      (∀ xHat : E, MapClusterPt xHat atTop (fun l : ℕ ↦ (s (tIdx l + 1)).1) →
        (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (totalObj f g (Real.sigmoid ω)) xHat) :=
  theorem_a6 hf hLf hg hLg hM hM0 hcoer (Real.sigmoid_nonneg ω)
    ha hρ0 hρ1 hγ0 hγ1 hσ hε₀ hαmin hα_init

end MainConvergence

/-! ### 4. Intended-domain two-dimensional nonconvex nonsmooth MRI witness -/

section IntendedDomainWitness

/-- Target observation vector $(1, -1) \in \mathbb{R}^2$ for the two-dimensional MRI witness. -/
noncomputable def mriWitnessTarget : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), -1]

/-- Quadratic MRI data-fidelity term $f(x) = \frac{1}{2} \|x - (1, -1)\|^2$ on $\mathbb{R}^2$. -/
noncomputable def mriWitnessFidelity : EuclideanSpace ℝ (Fin 2) → ℝ :=
  mriDataFidelity (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) mriWitnessTarget

/-- Two-channel feature extractor on $\mathbb{R}^2$: channel `0` applies a shifted and scaled
$C^{1,1}$ `smoothedReLU 1` activation in coordinate `0` and `smoothedReLU 1` in coordinate `1`
(making the composite regularizer and total objective genuinely nonconvex), and channel `1` is
the identity map (producing a nonsmooth norm cusp at the origin). -/
noncomputable def mriWitnessFeatures :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun x ↦ WithLp.toLp 2 ![10 * smoothedReLU 1 (x 0) - 10, smoothedReLU 1 (x 1)]
  | 1 => fun x ↦ x

/-- Helper: diagonal continuous linear map on `EuclideanSpace ℝ (Fin 2)` scaling coordinate `i`
by `d i`. -/
private noncomputable def diag2CLM (d : Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ d i • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i)

/-- Helper: operator norm bound for `diag2CLM d` from a uniform bound on `|d i|`. -/
private lemma norm_diag2CLM_le {d : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i : Fin 2, |d i| ≤ C) : ‖diag2CLM d‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖diag2CLM d v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : diag2CLM d v 0 = d 0 * v 0 := rfl
    have h1 : diag2CLM d v 1 = d 1 * v 1 := rfl
    rw [h0, h1]
    have hd0 : (d 0) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd 0) 2
    have hd1 : (d 1) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd 1) 2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg v))

/-- Helper: diagonal derivative entries of channel `0` of `mriWitnessFeatures`. -/
private noncomputable def mriWitnessDeriv0 (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ
  | 0 => 10 * smoothedReLUDeriv 1 (x 0)
  | 1 => smoothedReLUDeriv 1 (x 1)

/-- Helper: exact Fréchet derivative of channel `0` of `mriWitnessFeatures`. -/
private lemma hasFDerivAt_mriWitnessFeatures_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (mriWitnessFeatures 0) (diag2CLM (mriWitnessDeriv0 x)) x := by
  have hfun : mriWitnessFeatures 0 =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun z : EuclideanSpace ℝ (Fin 2) ↦
          fun i : Fin 2 ↦
            if i = 0 then 10 * smoothedReLU 1 (z 0) - 10 else smoothedReLU 1 (z 1) := by
    ext z i
    fin_cases i <;> rfl
  rw [hfun]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp x ?_
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · let prj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hcomp := (((hasDerivAt_smoothedReLU zero_lt_one (prj0 x)).const_mul 10).sub_const 10)
      |>.hasFDerivAt.comp x prj0.hasFDerivAt
    have hfd :
        HasFDerivAt ((fun t ↦ 10 * smoothedReLU 1 t - 10) ∘ prj0)
          (mriWitnessDeriv0 x 0 • prj0) x := by
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul, prj0, PiLp.proj_apply, mriWitnessDeriv0, mul_comm]
    exact hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)
  · let prj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hcomp := (hasDerivAt_smoothedReLU zero_lt_one (prj1 x)).hasFDerivAt.comp x prj1.hasFDerivAt
    have hfd :
        HasFDerivAt (smoothedReLU 1 ∘ prj1)
          (mriWitnessDeriv0 x 1 • prj1) x := by
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul, prj1, PiLp.proj_apply, mriWitnessDeriv0, mul_comm]
    refine hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- Helper: `fderiv` of channel `0` of `mriWitnessFeatures`. -/
private lemma fderiv_mriWitnessFeatures_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (mriWitnessFeatures 0) x = diag2CLM (mriWitnessDeriv0 x) :=
  (hasFDerivAt_mriWitnessFeatures_zero x).fderiv

/-- Helper: every channel of `mriWitnessFeatures` is globally Fréchet differentiable. -/
private lemma differentiable_mriWitnessFeatures (j : Fin 2) :
    Differentiable ℝ (mriWitnessFeatures j) := by
  fin_cases j
  · exact fun x ↦ (hasFDerivAt_mriWitnessFeatures_zero x).differentiableAt
  · exact differentiable_id

/-- Helper: every channel of `mriWitnessFeatures` has `5`-Lipschitz Fréchet derivative. -/
private lemma lipschitz_fderiv_mriWitnessFeatures (j : Fin 2)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (mriWitnessFeatures j) x₁ - fderiv ℝ (mriWitnessFeatures j) x₂‖ ≤
      5 * ‖x₁ - x₂‖ := by
  fin_cases j
  · change ‖fderiv ℝ (mriWitnessFeatures 0) x₁ - fderiv ℝ (mriWitnessFeatures 0) x₂‖ ≤
      5 * ‖x₁ - x₂‖
    rw [fderiv_mriWitnessFeatures_zero, fderiv_mriWitnessFeatures_zero]
    have hsub :
        diag2CLM (mriWitnessDeriv0 x₁) - diag2CLM (mriWitnessDeriv0 x₂) =
          diag2CLM (fun i ↦ mriWitnessDeriv0 x₁ i - mriWitnessDeriv0 x₂ i) := by
      ext v i
      change mriWitnessDeriv0 x₁ i * v i - mriWitnessDeriv0 x₂ i * v i =
        (mriWitnessDeriv0 x₁ i - mriWitnessDeriv0 x₂ i) * v i
      ring
    rw [hsub]
    refine norm_diag2CLM_le (by positivity) fun i ↦ ?_
    fin_cases i
    · change |10 * smoothedReLUDeriv 1 (x₁ 0) - 10 * smoothedReLUDeriv 1 (x₂ 0)| ≤ 5 * ‖x₁ - x₂‖
      have h1 := abs_smoothedReLUDeriv_sub_le zero_lt_one (x₁ 0) (x₂ 0)
      have h2 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 0
      have hmul :
          |10 * smoothedReLUDeriv 1 (x₁ 0) - 10 * smoothedReLUDeriv 1 (x₂ 0)| =
            10 * |smoothedReLUDeriv 1 (x₁ 0) - smoothedReLUDeriv 1 (x₂ 0)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      rw [hmul]
      linarith [abs_nonneg (x₁ 0 - x₂ 0)]
    · change |smoothedReLUDeriv 1 (x₁ 1) - smoothedReLUDeriv 1 (x₂ 1)| ≤ 5 * ‖x₁ - x₂‖
      have h1 := abs_smoothedReLUDeriv_sub_le zero_lt_one (x₁ 1) (x₂ 1)
      have h2 : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1
      linarith [abs_nonneg (x₁ 1 - x₂ 1), norm_nonneg (x₁ - x₂)]
  · change ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) x₁ -
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) x₂‖ ≤ 5 * ‖x₁ - x₂‖
    rw [fderiv_fun_id, fderiv_fun_id, sub_self, norm_zero]
    positivity

/-- Helper: channel `0` of `mriWitnessFeatures` is nonlinear. -/
private lemma mriWitnessFeatures_zero_nonlinear :
    mriWitnessFeatures 0 (WithLp.toLp 2 ![(-1 : ℝ), 0] + WithLp.toLp 2 ![(1 : ℝ), 0]) ≠
      mriWitnessFeatures 0 (WithLp.toLp 2 ![(-1 : ℝ), 0]) +
        mriWitnessFeatures 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
  intro heq
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  simp only [mriWitnessFeatures, PiLp.add_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    neg_add_cancel, smoothedReLU_apply] at h0
  norm_num at h0

/-- Helper: the total variational objective `totalObj mriWitnessFidelity mriWitnessFeatures
(Real.sigmoid 0)` is genuinely nonconvex on `ℝ²`. -/
private lemma not_convexOn_totalObj_mriWitness :
    ¬ ConvexOn ℝ Set.univ
        (totalObj mriWitnessFidelity mriWitnessFeatures (Real.sigmoid 0)) := by
  intro hconv
  let xL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -1]
  let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  let xM : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
  have hmid : (1 / 2 : ℝ) • xL + (1 / 2 : ℝ) • xR = xM := by
    ext i
    fin_cases i
    · simp [xL, xR, xM, PiLp.add_apply, PiLp.smul_apply]
    · simp [xL, xR, xM, PiLp.add_apply, PiLp.smul_apply]
      norm_num
  have hineq := hconv.2 (Set.mem_univ xL) (Set.mem_univ xR)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  have hfL : mriWitnessFidelity xL = 2 := by
    rw [mriWitnessFidelity, mriDataFidelity_apply, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, xL, mriWitnessTarget]
    norm_num
  have hfR : mriWitnessFidelity xR = 0 := by
    rw [mriWitnessFidelity, mriDataFidelity_apply, EuclideanSpace.norm_sq_eq]
    simp [xR, mriWitnessTarget]
  have hfM : mriWitnessFidelity xM = 1 / 2 := by
    rw [mriWitnessFidelity, mriDataFidelity_apply, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, xM, mriWitnessTarget]
  have hg0L : ‖mriWitnessFeatures 0 xL‖ = 10 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp only [Fin.sum_univ_two, mriWitnessFeatures, xL, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, smoothedReLU_apply, Real.norm_eq_abs]
    norm_num
  have hg1L : ‖mriWitnessFeatures 1 xL‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, mriWitnessFeatures, xL, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have hg0R : ‖mriWitnessFeatures 0 xR‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, mriWitnessFeatures, xR, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, smoothedReLU_apply, Real.norm_eq_abs]
    norm_num
  have hg1R : ‖mriWitnessFeatures 1 xR‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, mriWitnessFeatures, xR, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have hg0M : ‖mriWitnessFeatures 0 xM‖ = 15 / 2 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp only [Fin.sum_univ_two, mriWitnessFeatures, xM, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, smoothedReLU_apply, Real.norm_eq_abs]
    norm_num
  have hg1M : ‖mriWitnessFeatures 1 xM‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, mriWitnessFeatures, xM, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  simp only [totalObj_apply, Real.sigmoid_zero, featureReg_apply, Fin.sum_univ_two,
    hfL, hfR, hfM, hg0L, hg1L, hg0R, hg1R, hg0M, hg1M, smul_eq_mul] at hineq
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Helper: the Clarke subdifferential of `featureReg mriWitnessFeatures` is nontrivial at the
origin, witnessing genuine nonsmoothness. -/
private lemma nontrivial_clarkeGradSubdiff_mriWitnessFeatures :
    (VariationalAnalysis.clarkeGradSubdiff (featureReg mriWitnessFeatures) 0).Nontrivial := by
  have hg_strict : ∀ j : Fin 2,
      HasStrictFDerivAt (mriWitnessFeatures j) (fderiv ℝ (mriWitnessFeatures j) 0) 0 :=
    fun j ↦ hasStrictFDerivAt_of_lipschitz_fderiv (differentiable_mriWitnessFeatures j)
      (lipschitz_fderiv_mriWitnessFeatures j) 0
  have hsub := clarkeGradSubdiff_featureReg_eq_norm_le_one hg_strict
  have h0_ne : mriWitnessFeatures 0 0 ≠ 0 := by
    intro h
    have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [mriWitnessFeatures, PiLp.zero_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      smoothedReLU_apply] at hc
    norm_num at hc
  have h1_eq : mriWitnessFeatures 1 0 = 0 := rfl
  have hI0 : zeroFeatureIdx mriWitnessFeatures 0 = {1} := by
    ext j
    fin_cases j
    · simp [h0_ne]
    · simp [h1_eq]
  have hf1 : fderiv ℝ (mriWitnessFeatures 1) 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fderiv_id
  let s₁ : EuclideanSpace ℝ (Fin 2) :=
    ∑ j ∈ nonzeroFeatureIdx mriWitnessFeatures 0,
      (fderiv ℝ (mriWitnessFeatures j) 0).adjoint
        (‖mriWitnessFeatures j 0‖⁻¹ • mriWitnessFeatures j 0)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congr_arg norm h
    rw [he₀_norm, norm_zero] at this
    exact one_ne_zero this
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) + s₁ ∈
      VariationalAnalysis.clarkeGradSubdiff (featureReg mriWitnessFeatures) 0 := by
    rw [hsub]
    refine ⟨0, fun _ _ ↦ by simp, ?_⟩
    simp [hI0, s₁]
  have hadj_id :
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).adjoint e₀ = e₀ :=
    ext_inner_right ℝ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  have hmem1 : e₀ + s₁ ∈
      VariationalAnalysis.clarkeGradSubdiff (featureReg mriWitnessFeatures) 0 := by
    rw [hsub]
    refine ⟨fun _ ↦ e₀, fun _ _ ↦ by simp [he₀_norm], ?_⟩
    simp [hI0, hf1, hadj_id, s₁]
  exact ⟨0 + s₁, hmem0, e₀ + s₁, hmem1, fun heq ↦ he₀_ne (add_right_cancel heq).symm⟩

/-- Concrete two-dimensional nonconvex nonsmooth MRI reconstruction witness: channel `0` is
nonlinear, the variational objective $\phi = f + \sigma(0) r$ is genuinely nonconvex, the
regularizer has nontrivial Clarke subdifferential at `0`, all standing smoothness and coercivity
assumptions hold jointly with sigmoid weight $\kappa = \sigma(0)$, and `theorem_a6_sigmoid`
unconditionally produces infinitely many smoothing reductions and an accumulation point $\hat{x}$
with $0 \in \partial \phi(\hat{x})$. -/
theorem theorem_a6_intended_domain_witness :
    let f := mriWitnessFidelity
    let g := mriWitnessFeatures
    let κ := Real.sigmoid 0
    let s := alg1Seq f g κ 1 (1 / 2) (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 1
    let tIdx := alg1ReductionIdx f g κ 1 (1 / 2) (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 1
    (g 0 (WithLp.toLp 2 ![(-1 : ℝ), 0] + WithLp.toLp 2 ![(1 : ℝ), 0]) ≠
        g 0 (WithLp.toLp 2 ![(-1 : ℝ), 0]) + g 0 (WithLp.toLp 2 ![(1 : ℝ), 0])) ∧
      ¬ ConvexOn ℝ Set.univ (totalObj f g κ) ∧
      (VariationalAnalysis.clarkeGradSubdiff (featureReg g) 0).Nontrivial ∧
      Set.Infinite
        { t : ℕ | Alg1Reduces f g κ 1 (1 / 2) (1 / 2) 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 1 t } ∧
      (∃ xHat : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xHat atTop (fun l : ℕ ↦ (s (tIdx l + 1)).1) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈
          VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) xHat) := by
  have hf : Differentiable ℝ mriWitnessFidelity :=
    differentiable_mriDataFidelity _ _
  have hLf : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      ‖gradient mriWitnessFidelity x₁ - gradient mriWitnessFidelity x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have h1 := lipschitz_gradient_mriDataFidelity
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) mriWitnessTarget x₁ x₂
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hsq : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hid 2
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  have hM : ∀ (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ‖fderiv ℝ (mriWitnessFeatures j) x‖ ≤ (10 : ℝ) := by
    intro j x
    fin_cases j
    · change ‖fderiv ℝ (mriWitnessFeatures 0) x‖ ≤ 10
      rw [fderiv_mriWitnessFeatures_zero]
      refine norm_diag2CLM_le (by norm_num) fun i ↦ ?_
      fin_cases i
      · change |10 * smoothedReLUDeriv 1 (x 0)| ≤ 10
        have hmem := smoothedReLUDeriv_mem_Icc zero_lt_one (x 0)
        rw [abs_of_nonneg (by linarith [hmem.1])]
        linarith [hmem.2]
      · change |smoothedReLUDeriv 1 (x 1)| ≤ 10
        have hmem := smoothedReLUDeriv_mem_Icc zero_lt_one (x 1)
        rw [abs_of_nonneg hmem.1]
        linarith [hmem.2]
    · change ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) x‖ ≤ 10
      rw [fderiv_fun_id]
      exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
  have hcoer : VariationalAnalysis.IsCoercive
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (totalObj mriWitnessFidelity mriWitnessFeatures (Real.sigmoid 0) x : EReal)) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro c
    let R : ℝ := ‖mriWitnessTarget‖ + Real.sqrt (2 * max c 0)
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hreg : 0 ≤ Real.sigmoid 0 * featureReg mriWitnessFeatures x :=
      mul_nonneg (Real.sigmoid_nonneg 0) (featureReg_nonneg _ _)
    have hdiff_ge : Real.sqrt (2 * max c 0) ≤ ‖x - mriWitnessTarget‖ := by
      have hrev : ‖x‖ - ‖mriWitnessTarget‖ ≤ ‖x - mriWitnessTarget‖ := norm_sub_norm_le x _
      linarith
    have hsq : 2 * max c 0 ≤ ‖x - mriWitnessTarget‖ ^ 2 := by
      calc
        2 * max c 0 = Real.sqrt (2 * max c 0) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ ‖x - mriWitnessTarget‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_ge 2
    have hf_ge : c ≤ mriWitnessFidelity x := by
      change c ≤ (1 / 2 : ℝ) * ‖x - mriWitnessTarget‖ ^ 2
      have hc : c ≤ max c 0 := le_max_left c 0
      linarith
    rw [totalObj_apply]
    linarith
  obtain ⟨hinf, ⟨xHat, hxHat⟩, hstat⟩ := theorem_a6_sigmoid (ω := 0)
    (a := 1) (ρ := 1 / 2) (γ := 1 / 2) (σ := 1) (α_min := 1) (α_init := fun _ ↦ 1)
    (τ := fun _ ↦ 1) (x₀ := 0) (ε₀ := 1)
    hf hLf differentiable_mriWitnessFeatures lipschitz_fderiv_mriWitnessFeatures
    hM (by norm_num) hcoer
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one (fun _ ↦ le_rfl)
  exact ⟨mriWitnessFeatures_zero_nonlinear, not_convexOn_totalObj_mriWitness,
    nontrivial_clarkeGradSubdiff_mriWitnessFeatures, hinf, ⟨xHat, hxHat, hstat xHat hxHat⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2110_00715
