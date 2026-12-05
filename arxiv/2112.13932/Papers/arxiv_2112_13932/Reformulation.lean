module

public import Papers.arxiv_2112_13932.SafetyAndReformulation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Tractable CVaR Reformulation (Theorem 3) and Numerical Experiment Analysis (Section V)

Formalizes Theorem 3 (Exact Tractable Reformulation, Corollary 5.1 of Esfahani and Kuhn 2018),
counterexamples to its printed errors (missing factor $\gamma$ on $\Delta_j$ and gradient dual norm
$\|u_j(x)\|_*$ vs. $\|x\|_*$), and the Section V certainty-equivalent optimality and arbitrarily
large constraint violation analysis of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021).

## Main results

- `cvarFunctional`, `cvarFunctional_eq_sInf_cvarShiftObj`,
  `isDRRiskFeasible_cvarFunctional_iff_isDRCVaRFeasible`,
  `isDRRiskFeasible_cvarFunctional_iff_tractable`: definition (Section IV, line 549),
  Rockafellar–Uryasev equivalence for $\mathbf{CVaR}_{\gamma, Q}(z)$, and direct equivalence with
  `IsDRRiskFeasible (cvarFunctional γ)` from Problem (5).
- `IsTractableAffineCVaRConstraint`, `isDRCVaRFeasible_affine_iff_tractable`,
  `isDRCVaRFeasible_multi_affine_iff_tractable`: general affine Theorem 3 reformulation under
  arbitrary dual pair `(rNorm, rDual)` of `PiLp` norms (`[p.HolderConjugate q]`) for affine
  constraints $a_j(\beta)^T x - b_j(\beta) = c_j(x) + u_j(x)^T \beta$, with $\gamma$-scaled
  risk threshold $\gamma \Delta_j$ and dual gradient norm $\|u_j(x)\|_* \le \lambda_j$
  (and symmetric $x \ge 0$ matching line 559 in the multi-constraint version).
- `IsTractableCVaRConstraint`, `isDRCVaRFeasible_bootstrap_iff_tractable`,
  `isDRCVaRFeasible_multi_iff_tractable`: Section V specialization (equation (13)) for
  $a_j(\beta)^T x - b_j(\beta) = \beta^T x - b_{j0}$ under the
  Euclidean 2-norm.
- `theorem3_printed_missing_gamma_counterexample` and `theorem3_printed_dual_norm_counterexample`:
  concrete counterexamples showing that omitting $\gamma$ on $\Delta_j$ (lines 555 and 585) or
  using $\|x\|_* \le \lambda_j$ in place of $\|u_j(x)\|_* \le \lambda_j$ (line 558) breaks exact
  equivalence with the distributionally robust CVaR constraint.
- `certaintyEquivalentOptimizer`, `certaintyEquivalent_example_optimal`,
  `certaintyEquivalent_example_violation_gt` (Section V, lines 571–600): exact optimality of
  $x_{CE}^* = \frac{1}{\hat{\beta}_{ni^*}} e_{i^*}$ and out-of-sample violation $> 150$.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix ChanceConstrained
open scoped ENNReal NNReal InnerProductSpace

/-! ### Section IV: Exact Tractable Reformulation for CVaR (Theorem 3) -/

/-- Conditional Value at Risk $\mathbf{CVaR}_\gamma(z)$ at level $\gamma \in (0, 1)$ from Section IV
(line 549):
$$\mathbf{CVaR}_{\gamma, Q}(z) := \inf_{\tau \in \mathbb{R}}
  \left(\mathbf{E}_Q\left[\frac{1}{\gamma} \max(z - \tau, 0)\right] + \tau\right).$$ -/
def cvarFunctional {Ξ : Type*} [MeasurableSpace Ξ] (γ : ℝ)
    (Q : Measure Ξ) (z : Ξ → ℝ) : ℝ :=
  sInf (Set.range fun τ : ℝ ↦ γ⁻¹ * (∫ ξ, max (z ξ - τ) 0 ∂Q) + τ)

lemma cvarFunctional_def {Ξ : Type*} [MeasurableSpace Ξ] (γ : ℝ)
    (Q : Measure Ξ) (z : Ξ → ℝ) :
    cvarFunctional γ Q z =
      sInf (Set.range fun τ : ℝ ↦ γ⁻¹ * (∫ ξ, max (z ξ - τ) 0 ∂Q) + τ) := by rfl

/-- Exact identification of `cvarFunctional γ Q z` with the Rockafellar–Uryasev infimum
`sInf (Set.range (ChanceConstrained.cvarShiftObj Q z γ))` via the sign change $t = -\tau$. -/
theorem cvarFunctional_eq_sInf_cvarShiftObj {Ξ : Type*} [MeasurableSpace Ξ] (γ : ℝ)
    (Q : Measure Ξ) (z : Ξ → ℝ) :
    cvarFunctional γ Q z = sInf (Set.range (ChanceConstrained.cvarShiftObj Q z γ)) := by
  rw [cvarFunctional_def]
  congr 1
  ext y
  simp only [Set.mem_range, ChanceConstrained.cvarShiftObj_apply]
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨-τ, ?_⟩
    simp [sub_eq_add_neg]
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    simp [sub_eq_add_neg]

/-- Finite-dimensional convex tractable constraint system from Theorem 3 (lines 553–560) for a
general affine parameter-dependent constraint $a(\beta)^T x - b(\beta) = c_0 + u^T \beta$ under
ground norm `PiLp rNorm` and dual norm `PiLp rDual`:
there exist $s \in \mathbb{R}^k$, $\tau \in \mathbb{R}$, and $\lambda \in \mathbb{R}$ satisfying:
- $\epsilon \lambda + \frac{1}{k} \sum_{i=1}^k s_i \le \Delta_{\mathrm{scaled}}$,
- $c_0 + u^T \hat{\beta}_n^{*i} - (1 - \gamma) \tau \le s_i$ for all $i = 1, \dots, k$,
- $\gamma \tau \le s_i$ for all $i = 1, \dots, k$,
- $\|u\|_{r_{\mathrm{dual}}} \le \lambda$. -/
def IsTractableAffineCVaRConstraint {k p : ℕ} (rNorm rDual : ℝ≥0∞)
    (βStar : Fin k → PiLp rNorm (fun _ : Fin p ↦ ℝ))
    (c₀ : ℝ) (u : Fin p → ℝ) (ε γ Δscaled : ℝ) : Prop :=
  ∃ (s : Fin k → ℝ) (τ lam : ℝ),
    ε * lam + (k : ℝ)⁻¹ * (∑ i : Fin k, s i) ≤ Δscaled ∧
    (∀ i : Fin k, c₀ + u ⬝ᵥ (WithLp.ofLp (βStar i)) - (1 - γ) * τ ≤ s i) ∧
    (∀ i : Fin k, γ * τ ≤ s i) ∧
    ‖WithLp.toLp rDual u‖ ≤ lam

lemma isTractableAffineCVaRConstraint_def {k p : ℕ} (rNorm rDual : ℝ≥0∞)
    (βStar : Fin k → PiLp rNorm (fun _ : Fin p ↦ ℝ))
    (c₀ : ℝ) (u : Fin p → ℝ) (ε γ Δscaled : ℝ) :
    IsTractableAffineCVaRConstraint rNorm rDual βStar c₀ u ε γ Δscaled ↔
      ∃ (s : Fin k → ℝ) (τ lam : ℝ),
        ε * lam + (k : ℝ)⁻¹ * (∑ i : Fin k, s i) ≤ Δscaled ∧
        (∀ i : Fin k, c₀ + u ⬝ᵥ (WithLp.ofLp (βStar i)) - (1 - γ) * τ ≤ s i) ∧
        (∀ i : Fin k, γ * τ ≤ s i) ∧
        ‖WithLp.toLp rDual u‖ ≤ lam := Iff.rfl

/-- General affine Theorem 3 (Exact Tractable Reformulation, Corollary 5.1 of Esfahani and Kuhn
2018, lines 550–563): for any conjugate `PiLp` exponent pair
$(r_{\mathrm{norm}}, r_{\mathrm{dual}})$ with $1 \le r_{\mathrm{norm}}$, sample count $k > 0$,
radius $\epsilon \ge 0$, CVaR level $\gamma \in (0, 1)$, and affine parameter map
$\beta \mapsto c_0 + u^T \beta$, the distributionally robust CVaR constraint
$$\sup_{Q \in \mathcal{P}} \mathbf{CVaR}_{\gamma, Q}(c_0 + u^T \hat{\beta}_n) \le \Delta$$
over the $1$-Wasserstein ball $\mathcal{P}$ centered at $\Phi_k^*(\hat{F}_n)$ holds if and only
if `IsTractableAffineCVaRConstraint rNorm rDual βStar c₀ u ε γ (γ * Δ)` holds. -/
theorem isDRCVaRFeasible_affine_iff_tractable {k p : ℕ} (rNorm rDual : ℝ≥0∞)
    [Fact (1 ≤ rNorm)] [rNorm.HolderConjugate rDual] (hk : 0 < k)
    (βStar : Fin k → PiLp rNorm (fun _ : Fin p ↦ ℝ))
    (c₀ : ℝ) (u : Fin p → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (Δ : ℝ) :
    ChanceConstrained.IsDRCVaRFeasible
        (ChanceConstrained.empiricalWassersteinBall 1 Set.univ βStar ε)
        (fun β : PiLp rNorm (fun _ : Fin p ↦ ℝ) ↦ u ⬝ᵥ β.ofLp + (c₀ - Δ)) γ ↔
      IsTractableAffineCVaRConstraint rNorm rDual βStar c₀ u ε γ (γ * Δ) := by
  rw [ChanceConstrained.isDRCVaRFeasible_univ_iff_exists_slack (p := rNorm) (q := rDual) hk
    βStar u (c₀ - Δ) hε hγ, isTractableAffineCVaRConstraint_def]
  constructor
  · rintro ⟨t, s0, hs0_nn, hs0_ge, hsum_le⟩
    let τ : ℝ := Δ - t
    let s : Fin k → ℝ := fun i ↦ s0 i + γ * τ
    let lam : ℝ := ‖WithLp.toLp rDual u‖
    refine ⟨s, τ, lam, ?_, fun i ↦ ?_, fun i ↦ ?_, le_rfl⟩
    · have hsum_s : ∑ i : Fin k, s i = (∑ i : Fin k, s0 i) + (k : ℝ) * (γ * τ) := by
        simp [s, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [hsum_s, mul_add, inv_mul_cancel_left₀ hk0]
      dsimp only [τ, lam]
      linarith
    · have hi := hs0_ge i
      dsimp only [s, τ]
      linarith
    · have hi := hs0_nn i
      dsimp only [s]
      linarith
  · rintro ⟨s, τ, lam, hsum_le, hs_ge, hs_tau, hlam⟩
    let t : ℝ := Δ - τ
    let s0 : Fin k → ℝ := fun i ↦ s i - γ * τ
    refine ⟨t, s0, fun i ↦ sub_nonneg.mpr (hs_tau i), fun i ↦ ?_, ?_⟩
    · have hi := hs_ge i
      dsimp only [s0, t]
      linarith
    · have hsum_s0 : ∑ i : Fin k, s0 i = (∑ i : Fin k, s i) - (k : ℝ) * (γ * τ) := by
        simp [s0, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hε_lam : ε * ‖WithLp.toLp rDual u‖ ≤ ε * lam :=
        mul_le_mul_of_nonneg_left hlam hε
      rw [hsum_s0, mul_sub, inv_mul_cancel_left₀ hk0]
      dsimp only [t]
      linarith

/-- Multi-constraint general affine Theorem 3 (lines 550–563): for $m$ constraints satisfying
$a_j(\beta)^T x - b_j(\beta) = c_j(x) + u_j(x)^T \beta$, distributionally robust CVaR feasibility
of $x \ge 0$ across all $j = 1, \dots, m$ is equivalent to the finite-dimensional convex system
with $\gamma \Delta_j$ and dual gradient norm $\|u_j(x)\|_{r_{\mathrm{dual}}} \le \lambda_j$.
Note: Theorem 3 (line 559) includes $x \ge 0$ even though Problem (5) (lines 210–216) does not
constrain $x \ge 0$, so both sides here symmetrically carry $x \ge 0$; for arbitrary unconstrained
$x$, see `isDRRiskFeasible_cvarFunctional_iff_tractable`. -/
theorem isDRCVaRFeasible_multi_affine_iff_tractable {m k p d : ℕ}
    (rNorm rDual : ℝ≥0∞) [Fact (1 ≤ rNorm)] [rNorm.HolderConjugate rDual] (hk : 0 < k)
    (βStar : Fin k → PiLp rNorm (fun _ : Fin p ↦ ℝ))
    (a : Fin m → PiLp rNorm (fun _ : Fin p ↦ ℝ) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → PiLp rNorm (fun _ : Fin p ↦ ℝ) → ℝ)
    (c₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d) → Fin p → ℝ)
    (haff : ∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin d))
      (β : PiLp rNorm (fun _ : Fin p ↦ ℝ)),
      (a j β).ofLp ⬝ᵥ x.ofLp - b j β = u j x ⬝ᵥ β.ofLp + c₀ j x)
    {ε : ℝ} (hε : 0 ≤ ε) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((∀ i : Fin d, 0 ≤ x.ofLp i) ∧
      ∀ j : Fin m, ChanceConstrained.IsDRCVaRFeasible
        (ChanceConstrained.empiricalWassersteinBall 1 Set.univ βStar ε)
        (fun β : PiLp rNorm (fun _ : Fin p ↦ ℝ) ↦
          ((a j β).ofLp ⬝ᵥ x.ofLp - b j β) - Δ j) γ) ↔
      ((∀ i : Fin d, 0 ≤ x.ofLp i) ∧
        ∀ j : Fin m,
          IsTractableAffineCVaRConstraint rNorm rDual βStar (c₀ j x) (u j x) ε γ (γ * Δ j)) := by
  refine and_congr_right' (forall_congr' fun j ↦ ?_)
  have hfun : (fun β : PiLp rNorm (fun _ : Fin p ↦ ℝ) ↦
      ((a j β).ofLp ⬝ᵥ x.ofLp - b j β) - Δ j) =
      fun β : PiLp rNorm (fun _ : Fin p ↦ ℝ) ↦ u j x ⬝ᵥ β.ofLp + (c₀ j x - Δ j) := by
    funext β
    rw [haff j x β]
    ring
  rw [hfun]
  exact isDRCVaRFeasible_affine_iff_tractable rNorm rDual hk βStar (c₀ j x) (u j x) hε hγ (Δ j)

/-- Bridge between Problem (5) (`IsDRRiskFeasible (cvarFunctional γ)` from `Defs.lean`) and
`ChanceConstrained.IsDRCVaRFeasible` over the $1$-Wasserstein bootstrap ambiguity ball
`bootstrapAmbiguitySet 1 βStar ε` for affine-in-$\beta$ safety constraints. -/
theorem isDRRiskFeasible_cvarFunctional_iff_isDRCVaRFeasible {m k p d : ℕ} (hk : 0 < k)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p))
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (c₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d) → Fin p → ℝ)
    (haff : ∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin p)),
      affineSafetyViolation (a j) (b j) β x = u j x ⬝ᵥ β.ofLp + c₀ j x)
    {ε γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsDRRiskFeasible (cvarFunctional γ) (bootstrapAmbiguitySet 1 βStar ε) a b Δ x ↔
      ∀ j : Fin m, ChanceConstrained.IsDRCVaRFeasible (bootstrapAmbiguitySet 1 βStar ε)
        (fun β : EuclideanSpace ℝ (Fin p) ↦
          affineSafetyViolation (a j) (b j) β x - Δ j) γ := by
  rw [isDRRiskFeasible_iff]
  simp_rw [ChanceConstrained.isDRCVaRFeasible_iff]
  refine forall_congr' fun j ↦ forall₂_congr fun Q hQ ↦ ?_
  have : IsProbabilityMeasure Q := (mem_bootstrapAmbiguitySet_iff.mp hQ).1
  have hQ_mom : TauCeti.HasFiniteMoment 1 Q := by
    rw [bootstrapAmbiguitySet_def] at hQ
    exact ChanceConstrained.hasFiniteMoment_of_mem_empiricalWassersteinBall hk hQ
  let f : EuclideanSpace ℝ (Fin p) → ℝ := fun β ↦ affineSafetyViolation (a j) (b j) β x
  let uVec : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (u j x)
  have hlip : LipschitzWith ‖uVec‖₊ (fun β : EuclideanSpace ℝ (Fin p) ↦ f β - Δ j) := by
    refine LipschitzWith.of_dist_le_mul fun β₁ β₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
    have hsub : (f β₁ - Δ j) - (f β₂ - Δ j) = ⟪uVec, β₁ - β₂⟫_ℝ := by
      dsimp only [f, uVec]
      rw [haff j x β₁, haff j x β₂, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply]
      have hdiff : ∑ i, u j x i * β₁.ofLp i - ∑ i, u j x i * β₂.ofLp i =
          ∑ i, (β₁.ofLp i - β₂.ofLp i) * u j x i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith only [hdiff]
    rw [hsub]
    exact abs_real_inner_le_norm uVec (β₁ - β₂)
  have hint_sub : Integrable (fun β ↦ f β - Δ j) Q :=
    hQ_mom.integrable_of_lipschitzWith hlip
  have hint_f : Integrable f Q := by
    have heq : f = fun β ↦ (f β - Δ j) + Δ j := funext fun β ↦ by ring
    rw [heq]
    exact hint_sub.add (integrable_const (Δ j))
  have hshift : ∀ t : ℝ, ChanceConstrained.cvarShiftObj Q (fun β ↦ f β - Δ j) γ t =
      ChanceConstrained.cvarShiftObj Q f γ (t - Δ j) - Δ j := fun t ↦ by
    simp only [ChanceConstrained.cvarShiftObj_apply]
    have heq : (fun β ↦ max (f β - Δ j + t) 0) = fun β ↦ max (f β + (t - Δ j)) 0 := by
      funext β; ring_nf
    rw [heq]
    ring
  have hleast := ChanceConstrained.isLeast_range_cvarShiftObj hint_f hγ
  rw [ChanceConstrained.isMeasureCVaRFeasible_iff, cvarFunctional_eq_sInf_cvarShiftObj]
  refine ⟨fun hcv ↦ ⟨hint_sub, ?_⟩, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hleast.1
    refine ⟨u₀ + Δ j, ?_⟩
    rw [hshift (u₀ + Δ j), add_sub_cancel_right, hu₀, hleast.csInf_eq] at *
    linarith
  · rintro ⟨_, t, ht⟩
    rw [hshift t] at ht
    rw [hleast.csInf_eq]
    exact (hleast.2 ⟨t - Δ j, rfl⟩).trans (by linarith)

/-- Exact tractable reformulation of Problem (5) (`IsDRRiskFeasible (cvarFunctional γ)`) over
the $1$-Wasserstein bootstrap ambiguity ball `bootstrapAmbiguitySet 1 βStar ε` for arbitrary
unconstrained $x \in \mathbb{R}^d$ under the Euclidean $2$-norm. -/
theorem isDRRiskFeasible_cvarFunctional_iff_tractable {m k p d : ℕ} (hk : 0 < k)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p))
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (c₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d) → Fin p → ℝ)
    (haff : ∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin p)),
      affineSafetyViolation (a j) (b j) β x = u j x ⬝ᵥ β.ofLp + c₀ j x)
    {ε : ℝ} (hε : 0 ≤ ε) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsDRRiskFeasible (cvarFunctional γ) (bootstrapAmbiguitySet 1 βStar ε) a b Δ x ↔
      ∀ j : Fin m,
        IsTractableAffineCVaRConstraint 2 2 βStar (c₀ j x) (u j x) ε γ (γ * Δ j) := by
  rw [isDRRiskFeasible_cvarFunctional_iff_isDRCVaRFeasible hk βStar a b c₀ u haff hγ Δ x]
  refine forall_congr' fun j ↦ ?_
  have hfun : (fun β : EuclideanSpace ℝ (Fin p) ↦
      affineSafetyViolation (a j) (b j) β x - Δ j) =
      fun β : EuclideanSpace ℝ (Fin p) ↦ u j x ⬝ᵥ β.ofLp + (c₀ j x - Δ j) := by
    funext β
    rw [haff j x β]
    ring
  rw [hfun, bootstrapAmbiguitySet_def]
  exact isDRCVaRFeasible_affine_iff_tractable 2 2 hk βStar (c₀ j x) (u j x) hε hγ (Δ j)

/-- Specialization of `IsTractableAffineCVaRConstraint` to the Section V parameter dependence
$a_j(\beta)^T x - b_j(\beta) = \beta^T x - b_{j0}$ under ground norm `PiLp 2` and dual norm
`PiLp rDual`. -/
def IsTractableCVaRConstraint {k p : ℕ} (rDual : ℝ≥0∞)
    (βStar : Fin k → PiLp 2 (fun _ : Fin p ↦ ℝ))
    (b₀ ε γ Δscaled : ℝ) (x : PiLp 2 (fun _ : Fin p ↦ ℝ)) : Prop :=
  IsTractableAffineCVaRConstraint 2 rDual βStar (-b₀) x.ofLp ε γ Δscaled

lemma isTractableCVaRConstraint_def {k p : ℕ} (rDual : ℝ≥0∞)
    (βStar : Fin k → PiLp 2 (fun _ : Fin p ↦ ℝ))
    (b₀ ε γ Δscaled : ℝ) (x : PiLp 2 (fun _ : Fin p ↦ ℝ)) :
    IsTractableCVaRConstraint rDual βStar b₀ ε γ Δscaled x ↔
      ∃ (s : Fin k → ℝ) (τ lam : ℝ),
        ε * lam + (k : ℝ)⁻¹ * (∑ i : Fin k, s i) ≤ Δscaled ∧
        (∀ i : Fin k, (WithLp.ofLp (βStar i)) ⬝ᵥ (WithLp.ofLp x) - b₀ - (1 - γ) * τ ≤ s i) ∧
        (∀ i : Fin k, γ * τ ≤ s i) ∧
        ‖WithLp.toLp rDual (WithLp.ofLp x)‖ ≤ lam := by
  simp only [IsTractableCVaRConstraint, isTractableAffineCVaRConstraint_def]
  constructor <;> rintro ⟨s, τ, lam, h1, h2, h3, h4⟩ <;> refine ⟨s, τ, lam, h1, fun i ↦ ?_, h3, h4⟩
  · simpa only [dotProduct_comm, neg_add_eq_sub] using h2 i
  · simpa only [dotProduct_comm, neg_add_eq_sub] using h2 i

/-- Theorem 3 specialized to $a(\beta)^T x - b(\beta) = \beta^T x - b_0$ (equation (13), of
Section V) under the Euclidean 2-norm and $\gamma$-scaled risk budget
$\gamma \Delta$. -/
theorem isDRCVaRFeasible_bootstrap_iff_tractable {k p : ℕ} (hk : 0 < k)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p))
    (b₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Δ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ChanceConstrained.IsDRCVaRFeasible (bootstrapAmbiguitySet 1 βStar ε)
        (fun β : EuclideanSpace ℝ (Fin p) ↦ x.ofLp ⬝ᵥ β.ofLp + (-b₀ - Δ)) γ ↔
      IsTractableCVaRConstraint 2 βStar b₀ ε γ (γ * Δ) x := by
  rw [bootstrapAmbiguitySet_def, IsTractableCVaRConstraint]
  exact isDRCVaRFeasible_affine_iff_tractable 2 2 hk βStar (-b₀) x.ofLp hε hγ Δ

/-- Multi-constraint Section V specialization of Theorem 3 and equation (13)
with $a_j(\beta)^T x - b_j(\beta) = \beta^T x - b_{j0}$ and symmetric $x \ge 0$. -/
theorem isDRCVaRFeasible_multi_iff_tractable {m k p : ℕ} (hk : 0 < k)
    (βStar : Fin k → EuclideanSpace ℝ (Fin p))
    (b₀ : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Δ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ((∀ i : Fin p, 0 ≤ x.ofLp i) ∧
      ∀ j : Fin m, ChanceConstrained.IsDRCVaRFeasible (bootstrapAmbiguitySet 1 βStar ε)
        (fun β : EuclideanSpace ℝ (Fin p) ↦ x.ofLp ⬝ᵥ β.ofLp + (-b₀ j - Δ j)) γ) ↔
      ((∀ i : Fin p, 0 ≤ x.ofLp i) ∧
        ∀ j : Fin m, IsTractableCVaRConstraint 2 βStar (b₀ j) ε γ (γ * Δ j) x) :=
  and_congr_right' (forall_congr' fun j ↦
    isDRCVaRFeasible_bootstrap_iff_tractable hk βStar (b₀ j) hε hγ (Δ j) x)

/-! ### Errata Counterexamples for Printed Theorem 3 -/

/-- Counterexample to the printed RHS $\Delta_j$ (omitting factor $\gamma$) in Theorem 3 (line 555)
and equation (13) (`\label{prob:opt_ex}`, line 585): for $k = 1, p = 1, \epsilon = 0,
\gamma = \frac{1}{2}, \Delta = 6, \hat{\beta}_n^{*1} = (10), b_0 = 0, x = (1)$, the unscaled
constraint $\epsilon \lambda + \frac{1}{k} \sum s_i \le \Delta$ holds, whereas distributionally
robust CVaR feasibility at level $\gamma$ fails. -/
theorem theorem3_printed_missing_gamma_counterexample :
    let βStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    IsTractableCVaRConstraint 2 βStar 0 0 (1 / 2) 6 x ∧
      ¬ ChanceConstrained.IsDRCVaRFeasible (bootstrapAmbiguitySet 1 βStar 0)
        (fun β : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp ⬝ᵥ β.ofLp + (-0 - 6)) (1 / 2) := by
  dsimp only
  let βStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  refine ⟨?_, ?_⟩
  · rw [isTractableCVaRConstraint_def]
    refine ⟨fun _ ↦ 5, 10, 1, by norm_num, fun _ ↦ ?_, fun _ ↦ by norm_num, ?_⟩
    · dsimp [βStar, x]
      simp only [dotProduct, Fin.sum_univ_one]
      norm_num
    · rw [EuclideanSpace.norm_eq]
      dsimp [x]
      simp
  · rw [isDRCVaRFeasible_bootstrap_iff_tractable (by norm_num) βStar 0 le_rfl
      (by constructor <;> norm_num) 6 x, isTractableCVaRConstraint_def]
    rintro ⟨s, τ, _lam, hsum, hge, htau, _hlam⟩
    have h1 : 10 - (1 / 2 : ℝ) * τ ≤ s 0 := by
      have h := hge 0
      dsimp only [βStar, x] at h
      simp only [dotProduct, Fin.sum_univ_one] at h
      linarith
    have h2 : (1 / 2 : ℝ) * τ ≤ s 0 := htau 0
    have hsum' : s 0 ≤ 3 := by
      rw [Fin.sum_univ_one] at hsum
      linarith
    linarith

/-- Counterexample to writing $\|x\|_* \le \lambda_j$ (line 558) instead of the gradient dual norm
$\|u_j(x)\|_* \le \lambda_j$ for general affine constraints $a_j(\beta)^T x - b_j(\beta)$ in
Theorem 3: for $k = 1, p = 1, d = 1, \epsilon = 1, \gamma = \frac{1}{2}, \Delta = 2,
\hat{\beta}_n^{*1} = (0), x = (1)$, and $a(\beta) = 2\beta, b(\beta) = 0$, replacing
$\|u(x)\|_* = 2$ by $\|x\|_* = 1$ admits a feasible tuple $(s, \tau, \lambda)$ even though
distributionally robust CVaR feasibility fails. -/
theorem theorem3_printed_dual_norm_counterexample :
    let βStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun β ↦ (2 : ℝ) • β
    (∃ (s : Fin 1 → ℝ) (τ lam : ℝ),
      (1 : ℝ) * lam + ((1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 1, s i) ≤ (1 / 2 : ℝ) * 2 ∧
      (∀ i : Fin 1, (a (βStar i)).ofLp ⬝ᵥ x.ofLp - 0 - (1 - 1 / 2 : ℝ) * τ ≤ s i) ∧
      (∀ i : Fin 1, (1 / 2 : ℝ) * τ ≤ s i) ∧
      ‖x‖ ≤ lam) ∧
      ¬ ChanceConstrained.IsDRCVaRFeasible (bootstrapAmbiguitySet 1 βStar 1)
        (fun β : EuclideanSpace ℝ (Fin 1) ↦ (a β).ofLp ⬝ᵥ x.ofLp - 2) (1 / 2) := by
  dsimp only
  let βStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun β ↦ (2 : ℝ) • β
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ ↦ 0, 0, 1, by norm_num, fun _ ↦ ?_, fun _ ↦ by norm_num, ?_⟩
    · dsimp [βStar, a]; simp
    · rw [EuclideanSpace.norm_eq]
      dsimp [x]; simp
  · let u : Fin 1 → ℝ := fun _ ↦ 2
    have hfun : (fun β : EuclideanSpace ℝ (Fin 1) ↦ (a β).ofLp ⬝ᵥ x.ofLp - 2) =
        fun β : EuclideanSpace ℝ (Fin 1) ↦ u ⬝ᵥ β.ofLp + (0 - 2) := by
      funext β
      simp [a, x, u, dotProduct]
      ring
    rw [hfun, bootstrapAmbiguitySet_def,
      isDRCVaRFeasible_affine_iff_tractable 2 2 (by norm_num) βStar 0 u zero_le_one
        (by constructor <;> norm_num) 2,
      isTractableAffineCVaRConstraint_def]
    rintro ⟨s, τ, lam, hsum, hge, htau, hlam⟩
    have h1 : -(1 / 2 : ℝ) * τ ≤ s 0 := by
      have h := hge 0
      simp only [βStar, u, dotProduct, Fin.sum_univ_one, WithLp.ofLp_zero, Pi.zero_apply,
        mul_zero, zero_add] at h
      linarith
    have h2 : (1 / 2 : ℝ) * τ ≤ s 0 := htau 0
    have hsum' : lam + s 0 ≤ 1 := by
      rw [Fin.sum_univ_one] at hsum
      linarith
    have hnorm : (2 : ℝ) ≤ lam := by
      have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [u]
      linarith
    linarith

/-! ### Section V: Numerical Experiment Analysis (Certainty-Equivalent Optimality and Risk) -/

/-- The certainty-equivalent candidate decision $x_{CE}^* = \frac{1}{\hat{\beta}_{ni^*}} e_{i^*}$
from Section V (line 579). -/
def certaintyEquivalentOptimizer {p : ℕ} (βHat : EuclideanSpace ℝ (Fin p))
    (iStar : Fin p) : EuclideanSpace ℝ (Fin p) :=
  (βHat.ofLp iStar)⁻¹ • EuclideanSpace.single iStar (1 : ℝ)

lemma certaintyEquivalentOptimizer_def {p : ℕ} (βHat : EuclideanSpace ℝ (Fin p))
    (iStar : Fin p) :
    certaintyEquivalentOptimizer βHat iStar =
      (βHat.ofLp iStar)⁻¹ • EuclideanSpace.single iStar (1 : ℝ) := by rfl

/-- Section V (lines 571–579): for the optimization problem (12)
$$\text{maximize } \mathbf{1}^T x \quad \text{subject to } \hat{\beta}_n^T x \le 1, \; x \ge 0,$$
if $\hat{\beta}_{ni^*} > 0$ and $i^* \in \arg\min_i \hat{\beta}_{ni}$ (so
$\hat{\beta}_{ni^*} \le \hat{\beta}_{ni}$ for all $i$), then
$x_{CE}^* = \frac{1}{\hat{\beta}_{ni^*}} e_{i^*}$ is feasible, has active constraint
$\hat{\beta}_n^T x_{CE}^* = 1$, and maximizes $\mathbf{1}^T x$ over all feasible $x$ with optimal
objective value $\frac{1}{\hat{\beta}_{ni^*}}$. -/
theorem certaintyEquivalent_example_optimal {p : ℕ}
    (βHat : EuclideanSpace ℝ (Fin p)) (iStar : Fin p)
    (hpos : 0 < βHat.ofLp iStar)
    (hmin : ∀ i : Fin p, βHat.ofLp iStar ≤ βHat.ofLp i) :
    let xCE := certaintyEquivalentOptimizer βHat iStar
    (∀ i : Fin p, 0 ≤ xCE.ofLp i) ∧
    βHat.ofLp ⬝ᵥ xCE.ofLp = 1 ∧
    (∑ i : Fin p, xCE.ofLp i = (βHat.ofLp iStar)⁻¹) ∧
    ∀ x : EuclideanSpace ℝ (Fin p),
      (∀ i : Fin p, 0 ≤ x.ofLp i) → βHat.ofLp ⬝ᵥ x.ofLp ≤ 1 →
        ∑ i : Fin p, x.ofLp i ≤ ∑ i : Fin p, xCE.ofLp i := by
  classical
  dsimp only
  have hsingle_apply : ∀ i : Fin p,
      (certaintyEquivalentOptimizer βHat iStar).ofLp i =
        if i = iStar then (βHat.ofLp iStar)⁻¹ else 0 := fun i ↦ by
    simp only [certaintyEquivalentOptimizer_def, WithLp.ofLp_smul, Pi.smul_apply,
      EuclideanSpace.single, PiLp.single, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hce_nn : ∀ i : Fin p, 0 ≤ (certaintyEquivalentOptimizer βHat iStar).ofLp i := fun i ↦ by
    rw [hsingle_apply i]
    split_ifs
    · exact inv_nonneg.mpr hpos.le
    · exact le_rfl
  have hce_dot : βHat.ofLp ⬝ᵥ (certaintyEquivalentOptimizer βHat iStar).ofLp = 1 := by
    simp only [dotProduct, hsingle_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_inv_cancel₀ hpos.ne']
  have hce_obj : ∑ i : Fin p, (certaintyEquivalentOptimizer βHat iStar).ofLp i =
      (βHat.ofLp iStar)⁻¹ := by
    simp only [hsingle_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨hce_nn, hce_dot, hce_obj, fun x hx_nn hx_le ↦ ?_⟩
  rw [hce_obj]
  have hbound : βHat.ofLp iStar * (∑ i : Fin p, x.ofLp i) ≤ 1 := by
    calc βHat.ofLp iStar * (∑ i : Fin p, x.ofLp i)
        = ∑ i : Fin p, βHat.ofLp iStar * x.ofLp i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin p, βHat.ofLp i * x.ofLp i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (hx_nn i)
      _ = βHat.ofLp ⬝ᵥ x.ofLp := rfl
      _ ≤ 1 := hx_le
  exact (le_inv_mul_iff₀ hpos).mpr (by linarith) |>.trans_eq (mul_one _)

/-- Section V (lines 578–580 and 600): the true out-of-sample constraint violation of the
certainty-equivalent optimizer $x_{CE}^* = \frac{1}{\hat{\beta}_{ni^*}} e_{i^*}$ equals
$\beta^T x_{CE}^* - 1 = \frac{\beta_{i^*}}{\hat{\beta}_{ni^*}} - 1$, which can be arbitrarily large
when $\hat{\beta}_{ni^*}$ is close to zero; in particular, in the paper's scenario
$\beta_{i^*} = 1$ (for $p = 10, \beta_i = 0.1 i$ at $i^* = 10$) and $\hat{\beta}_{ni^*} = 0.006$,
the constraint violation $\beta^T x_{CE}^* - 1 = \frac{497}{3}$ strictly exceeds $150$. -/
theorem certaintyEquivalent_example_violation_gt {p : ℕ}
    (β βHat : EuclideanSpace ℝ (Fin p)) (iStar : Fin p)
    (hpos : 0 < βHat.ofLp iStar) :
    (β.ofLp ⬝ᵥ (certaintyEquivalentOptimizer βHat iStar).ofLp - 1 =
      β.ofLp iStar / βHat.ofLp iStar - 1) ∧
    (∀ M : ℝ, 0 ≤ M → βHat.ofLp iStar < β.ofLp iStar / (M + 1) →
      M < β.ofLp ⬝ᵥ (certaintyEquivalentOptimizer βHat iStar).ofLp - 1) ∧
    ((1 : ℝ) / (0.006 : ℝ) - 1 > 150) := by
  classical
  have hsingle_apply : ∀ i : Fin p,
      (certaintyEquivalentOptimizer βHat iStar).ofLp i =
        if i = iStar then (βHat.ofLp iStar)⁻¹ else 0 := fun i ↦ by
    simp only [certaintyEquivalentOptimizer_def, WithLp.ofLp_smul, Pi.smul_apply,
      EuclideanSpace.single, PiLp.single, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hdot : β.ofLp ⬝ᵥ (certaintyEquivalentOptimizer βHat iStar).ofLp =
      β.ofLp iStar / βHat.ofLp iStar := by
    simp only [dotProduct, hsingle_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
  refine ⟨by rw [hdot], fun M hM hlt ↦ ?_, by norm_num⟩
  rw [hdot, lt_sub_iff_add_lt]
  have hM1 : 0 < M + 1 := by linarith
  have h1 : βHat.ofLp iStar * (M + 1) < β.ofLp iStar := (lt_div_iff₀ hM1).mp hlt
  exact (lt_div_iff₀ hpos).mpr (by linarith)

end Papers.arxiv_2112_13932
