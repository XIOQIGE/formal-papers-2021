module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09945.Existence
public import Papers.arxiv_2101_09945.EVImpactAndBoundaries
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian Coarse-Grained Power Density, Error Norms, and Feeder Models

This module formalizes Section 4 (``) and Appendix D (``) of
Haruki Tadano, Yoshihiko Susuki, and Atsushi Ishigame, *Asymptotic Assessment of Distribution
Voltage Profile Using a Nonlinear ODE Model* (`arXiv:2101.09945v1`):

1. **Gaussian Coarse-Grained Power Density (`\eqref{eqn:Gauss}`, Section 4, lines 645–651)**:
   Defined via Mathlib's canonical `ProbabilityTheory.gaussianPDFReal`, proving $C^\infty$ /
   $C^1([0, L])$ regularity, conservation of total active power $\int_{\mathbb{R}} p(x)\,dx =
   \sum_{i=1}^N P_i$ for $\sigma \neq 0$, and existence/uniqueness corollaries of Theorems 3.1–3.3.
2. **Multi-Feeder $\mathcal{L}^2$- and $\mathcal{L}^\infty$-like Error Norms (Section 4.2,
   lines 805–808)**: `feederL2ErrorNorm`, `singleFeederL2ErrorNorm`, `feederLInfErrorNorm`, and
   `singleFeederLInfErrorNorm`, together with nonnegativity, vanishing, and pointwise upper-bound
   properties for continuous error profiles.
3. **Concrete 5 km Simple Feeder & Appendix D Parameters (Section 4.1 & Appendix D)**:
   Instantiation of Theorems 3.1, 3.2, and 3.3 and the Section 4.1 EV-charging split
   ($\varepsilon_{\mathrm{ev}} = 0.4\varepsilon$ and
   $\varepsilon_{\mathrm{load}} = 0.6\varepsilon$) on the 5 km simple distribution feeder
   ($L = 5$, $G = 3.881$, $B = 6.856$, 3 loads of $0.133$ pu and 2 EV stations of $0.200$ pu at
   $0.5, 1.5, 2.5, 3.5, 4.5$ km), Appendix D's practical feeder admittance constants
   ($G = 2.329$, $B = 4.113$), and a joint intended-domain non-vacuity check showing the nonlinear
   TPBV solution has genuinely nontrivial ancillary profile with $s'(0) < 0$.

## Main declarations

- `Papers.arxiv_2101_09945.gaussianKernel`,
  `Papers.arxiv_2101_09945.gaussianCoarseGrainedPower`,
  `Papers.arxiv_2101_09945.contDiff_gaussianCoarseGrainedPower`,
  `Papers.arxiv_2101_09945.integral_gaussianCoarseGrainedPower`,
  `Papers.arxiv_2101_09945.exists_pos_eps_isNonlinearTPBVSolution_gaussian`,
  `Papers.arxiv_2101_09945.exists_unique_perturbationSolutions_up_to_order4_gaussian`,
  `Papers.arxiv_2101_09945.exists_unique_higherOrderVWSolution_gaussian`
- `Papers.arxiv_2101_09945.feederL2ErrorNorm`,
  `Papers.arxiv_2101_09945.singleFeederL2ErrorNorm`,
  `Papers.arxiv_2101_09945.feederLInfErrorNorm`,
  `Papers.arxiv_2101_09945.feederLInfErrorNorm_zero`,
  `Papers.arxiv_2101_09945.singleFeederLInfErrorNorm`
- `Papers.arxiv_2101_09945.simpleFeederLength`,
  `Papers.arxiv_2101_09945.simpleFeederConductance`,
  `Papers.arxiv_2101_09945.simpleFeederSusceptance`,
  `Papers.arxiv_2101_09945.practicalFeederConductance`,
  `Papers.arxiv_2101_09945.practicalFeederSusceptance`,
  `Papers.arxiv_2101_09945.simpleFeederLocations`,
  `Papers.arxiv_2101_09945.simpleFeederLocations_strictMono`,
  `Papers.arxiv_2101_09945.simpleFeederActivePowers`,
  `Papers.arxiv_2101_09945.simpleFeederPowerDensity`,
  `Papers.arxiv_2101_09945.simpleFeeder_exists_pos_eps_isNonlinearTPBVSolution`,
  `Papers.arxiv_2101_09945.simpleFeeder_exists_unique_perturbationSolutions_up_to_order4`,
  `Papers.arxiv_2101_09945.simpleFeeder_exists_unique_higherOrderVWSolution`,
  `Papers.arxiv_2101_09945.simpleFeeder_ev_load_split`,
  `Papers.arxiv_2101_09945.simpleFeeder_nontrivial_nonlinearTPBVSolution`

## Source correspondence

- Section 4 (`\eqref{eqn:Gauss}`, lines 645–651, 748, 805–808) & Appendix D (lines 669–676,
  1108–1115)

## Formalization notes

None for Section 4 or Appendix D. See `Papers/arxiv_2101_09945/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09945

/-! ### Section 4: Gaussian Coarse-Grained Power Density (`\eqref{eqn:Gauss}`) -/

/-- The 1D Gaussian coarse-graining kernel
$$G_\sigma(x - \xi) :=
  \frac{1}{\sqrt{2\pi\sigma^2}} \exp\left(-\frac{(x - \xi)^2}{2\sigma^2}\right)$$
defined via Mathlib's canonical `ProbabilityTheory.gaussianPDFReal` with mean $\xi$ and variance
$\sigma^2$ (`\eqref{eqn:Gauss}`, Section 4, lines 645–651). -/
noncomputable def gaussianKernel (σ ξ x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal ξ ⟨σ ^ 2, sq_nonneg σ⟩ x

theorem gaussianKernel_def (σ ξ x : ℝ) :
    gaussianKernel σ ξ x = ProbabilityTheory.gaussianPDFReal ξ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  rfl

@[simp, grind =]
theorem gaussianKernel_apply (σ ξ x : ℝ) :
    gaussianKernel σ ξ x = ProbabilityTheory.gaussianPDFReal ξ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  rfl

/-- Explicit formula matching `\eqref{eqn:Gauss}` in `arXiv:2101.09945v1`. -/
theorem gaussianKernel_eq (σ ξ x : ℝ) :
    gaussianKernel σ ξ x =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (- (x - ξ) ^ 2 / (2 * σ ^ 2)) := by
  have h := congrFun (ProbabilityTheory.gaussianPDFReal_def ξ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) x
  rw [gaussianKernel_apply, h, one_div]
  rfl

theorem gaussianKernel_nonneg (σ ξ x : ℝ) : 0 ≤ gaussianKernel σ ξ x :=
  ProbabilityTheory.gaussianPDFReal_nonneg ξ ⟨σ ^ 2, sq_nonneg σ⟩ x

theorem gaussianKernel_pos {σ : ℝ} (hσ : σ ≠ 0) (ξ x : ℝ) :
    0 < gaussianKernel σ ξ x := by
  apply ProbabilityTheory.gaussianPDFReal_pos
  intro h
  have hsq : σ ^ 2 = 0 := congr_arg Subtype.val h
  exact hσ (sq_eq_zero_iff.mp hsq)

theorem gaussianKernel_self (σ ξ : ℝ) :
    gaussianKernel σ ξ ξ = 1 / Real.sqrt (2 * Real.pi * σ ^ 2) := by
  rw [gaussianKernel_eq]
  simp

/-- The Gaussian coarse-grained power density function (`\eqref{eqn:Gauss}`, Section 4, lines
645–651) for $N$ loads and EV charging stations at locations $\xi_i$ with power injections $P_i$. -/
noncomputable def gaussianCoarseGrainedPower {N : ℕ} (σ : ℝ) (ξ P : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, P i * gaussianKernel σ (ξ i) x

theorem gaussianCoarseGrainedPower_def {N : ℕ} (σ : ℝ) (ξ P : Fin N → ℝ) (x : ℝ) :
    gaussianCoarseGrainedPower σ ξ P x = ∑ i : Fin N, P i * gaussianKernel σ (ξ i) x := by
  rfl

@[simp, grind =]
theorem gaussianCoarseGrainedPower_apply {N : ℕ} (σ : ℝ) (ξ P : Fin N → ℝ) (x : ℝ) :
    gaussianCoarseGrainedPower σ ξ P x = ∑ i : Fin N, P i * gaussianKernel σ (ξ i) x := by
  rfl

theorem gaussianCoarseGrainedPower_zero_power {N : ℕ} (σ : ℝ) (ξ : Fin N → ℝ) (x : ℝ) :
    gaussianCoarseGrainedPower σ ξ 0 x = 0 := by
  simp

theorem contDiff_gaussianKernel (σ ξ : ℝ) :
    ContDiff ℝ ⊤ (gaussianKernel σ ξ) := by
  have hfun : gaussianKernel σ ξ = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (- (x - ξ) ^ 2 / (2 * σ ^ 2)) :=
    funext (gaussianKernel_eq σ ξ)
  rw [hfun]
  exact contDiff_const.mul
    ((((contDiff_id.sub contDiff_const).pow 2).neg.div_const (2 * σ ^ 2)).exp)

theorem contDiff_gaussianCoarseGrainedPower {N : ℕ} (σ : ℝ) (ξ P : Fin N → ℝ) :
    ContDiff ℝ ⊤ (gaussianCoarseGrainedPower σ ξ P) := by
  change ContDiff ℝ ⊤ (fun x ↦ ∑ i : Fin N, P i * gaussianKernel σ (ξ i) x)
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_gaussianKernel σ (ξ i))

theorem contDiffOn_one_gaussianCoarseGrainedPower {N : ℕ} (L σ : ℝ) (ξ P : Fin N → ℝ) :
    ContDiffOn ℝ 1 (gaussianCoarseGrainedPower σ ξ P) (Set.Icc 0 L) :=
  ((contDiff_gaussianCoarseGrainedPower σ ξ P).of_le le_top).contDiffOn

theorem continuous_gaussianCoarseGrainedPower {N : ℕ} (σ : ℝ) (ξ P : Fin N → ℝ) :
    Continuous (gaussianCoarseGrainedPower σ ξ P) :=
  (contDiff_gaussianCoarseGrainedPower σ ξ P).continuous

theorem continuousOn_gaussianCoarseGrainedPower {N : ℕ} (L σ : ℝ) (ξ P : Fin N → ℝ) :
    ContinuousOn (gaussianCoarseGrainedPower σ ξ P) (Set.Icc 0 L) :=
  (continuous_gaussianCoarseGrainedPower σ ξ P).continuousOn

/-- Total power conservation of Gaussian coarse-graining (`\eqref{eqn:pq}`, `\eqref{eqn:Gauss}`):
for any nonzero width $\sigma \neq 0$, integrating the Gaussian coarse-grained power density over
$\mathbb{R}$ recovers the total discrete power injection $\sum_{i=1}^N P_i$. -/
theorem integral_gaussianCoarseGrainedPower {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (ξ P : Fin N → ℝ) :
    ∫ x : ℝ, gaussianCoarseGrainedPower σ ξ P x = ∑ i : Fin N, P i := by
  have hv_ne : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 := by
    intro h
    exact hσ (sq_eq_zero_iff.mp (congr_arg Subtype.val h))
  have hterm : ∀ i : Fin N,
      MeasureTheory.Integrable (fun x : ℝ ↦ P i * gaussianKernel σ (ξ i) x) ∧
      (∫ x : ℝ, P i * gaussianKernel σ (ξ i) x) = P i := by
    intro i
    refine ⟨(ProbabilityTheory.integrable_gaussianPDFReal (ξ i) ⟨σ ^ 2, sq_nonneg σ⟩).const_mul _,
      ?_⟩
    rw [MeasureTheory.integral_const_mul]
    change P i * (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal (ξ i) ⟨σ ^ 2, sq_nonneg σ⟩ x) = P i
    rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one (ξ i) hv_ne, mul_one]
  have haux : ∀ s : Finset (Fin N),
      MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ s, P i * gaussianKernel σ (ξ i) x) ∧
      (∫ x : ℝ, ∑ i ∈ s, P i * gaussianKernel σ (ξ i) x) = ∑ i ∈ s, P i := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a t ha ⟨ht_int, ht_eq⟩
      have hsum_eq : (fun x : ℝ ↦ ∑ i ∈ insert a t, P i * gaussianKernel σ (ξ i) x) =
          fun x : ℝ ↦ P a * gaussianKernel σ (ξ a) x +
            ∑ i ∈ t, P i * gaussianKernel σ (ξ i) x := by
        funext x; exact Finset.sum_insert ha
      rw [hsum_eq, Finset.sum_insert ha]
      refine ⟨(hterm a).1.add ht_int, ?_⟩
      rw [MeasureTheory.integral_add (hterm a).1 ht_int, (hterm a).2, ht_eq]
  exact (haux Finset.univ).2

/-- **Nonlinear TPBV Existence for Gaussian Coarse-Grained Power Profiles (Section 4, line 650 &
Theorem 3.1)**. -/
theorem exists_pos_eps_isNonlinearTPBVSolution_gaussian {N : ℕ} {L : ℝ} (hL : 0 < L)
    {G B : ℝ} (hGB : G ^ 2 + B ^ 2 ≠ 0) (σ : ℝ) (ξ P Q : Fin N → ℝ) :
    ∃ ε > 0, ∃ θ v s w : ℝ → ℝ,
      IsNonlinearTPBVSolution L (constConductance G) (constSusceptance B)
        (scaledPower ε (gaussianCoarseGrainedPower σ ξ P))
        (scaledPower ε (gaussianCoarseGrainedPower σ ξ Q)) θ v s w :=
  exists_pos_eps_isNonlinearTPBVSolution hL hGB
    (continuousOn_gaussianCoarseGrainedPower L σ ξ P)
    (continuousOn_gaussianCoarseGrainedPower L σ ξ Q)

/-- **Perturbation Hierarchy Existence and Uniqueness up to 4th Order for Gaussian Coarse-Grained
Power Profiles (Section 4, line 650 & Theorem 3.2)**. -/
theorem exists_unique_perturbationSolutions_up_to_order4_gaussian {N : ℕ} {L : ℝ} (hL : 0 < L)
    {G B : ℝ} (hGB : G ^ 2 + B ^ 2 ≠ 0) (σ : ℝ) (ξ P Q : Fin N → ℝ) :
    let p := gaussianCoarseGrainedPower σ ξ P
    let q := gaussianCoarseGrainedPower σ ξ Q
    (IsOrder1PerturbationSolution L G B p q
      (pertTheta1 L G B p q) (pertV1 L G B p q) (pertS1 L G B p q) (pertW1 L G B p q) ∧
    ∀ θ1 v1 s1 w1 : ℝ → ℝ, IsOrder1PerturbationSolution L G B p q θ1 v1 s1 w1 →
      Set.EqOn θ1 (pertTheta1 L G B p q) (Set.Icc 0 L) ∧
      Set.EqOn v1 (pertV1 L G B p q) (Set.Icc 0 L) ∧
      Set.EqOn s1 (pertS1 L G B p q) (Set.Icc 0 L) ∧
      Set.EqOn w1 (pertW1 L G B p q) (Set.Icc 0 L)) ∧
    (IsOrder2PerturbationSolution L G B p q
      (pertV1 L G B p q) (pertS1 L G B p q)
      (pertTheta2 L G B p q) (pertV2 L G B p q) pertS2 (pertW2 L G B p q) ∧
    ∀ θ2 v2 s2 w2 : ℝ → ℝ,
      IsOrder2PerturbationSolution L G B p q (pertV1 L G B p q) (pertS1 L G B p q) θ2 v2 s2 w2 →
        Set.EqOn θ2 (pertTheta2 L G B p q) (Set.Icc 0 L) ∧
        Set.EqOn v2 (pertV2 L G B p q) (Set.Icc 0 L) ∧
        Set.EqOn s2 pertS2 (Set.Icc 0 L) ∧
        Set.EqOn w2 (pertW2 L G B p q) (Set.Icc 0 L)) ∧
    (IsOrder3PerturbationSolution L G B p q
      (pertV1 L G B p q) (pertS1 L G B p q) (pertV2 L G B p q)
      (pertTheta3 L G B p q) (pertV3 L G B p q) pertS3 (pertW3 L G B p q) ∧
    ∀ θ3 v3 s3 w3 : ℝ → ℝ,
      IsOrder3PerturbationSolution L G B p q
        (pertV1 L G B p q) (pertS1 L G B p q) (pertV2 L G B p q) θ3 v3 s3 w3 →
        Set.EqOn θ3 (pertTheta3 L G B p q) (Set.Icc 0 L) ∧
        Set.EqOn v3 (pertV3 L G B p q) (Set.Icc 0 L) ∧
        Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧
        Set.EqOn w3 (pertW3 L G B p q) (Set.Icc 0 L)) ∧
    (IsOrder4PerturbationSolution L G B p q
      (pertV1 L G B p q) (pertS1 L G B p q) (pertV2 L G B p q) (pertV3 L G B p q)
      (pertTheta4 L G B p q) (pertV4 L G B p q) pertS4 (pertW4 L G B p q) ∧
    ∀ θ4 v4 s4 w4 : ℝ → ℝ,
      IsOrder4PerturbationSolution L G B p q
        (pertV1 L G B p q) (pertS1 L G B p q) (pertV2 L G B p q) (pertV3 L G B p q)
        θ4 v4 s4 w4 →
        Set.EqOn θ4 (pertTheta4 L G B p q) (Set.Icc 0 L) ∧
        Set.EqOn v4 (pertV4 L G B p q) (Set.Icc 0 L) ∧
        Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧
        Set.EqOn w4 (pertW4 L G B p q) (Set.Icc 0 L)) :=
  exists_unique_perturbationSolutions_up_to_order4 hL hGB
    (continuousOn_gaussianCoarseGrainedPower L σ ξ P)
    (continuousOn_gaussianCoarseGrainedPower L σ ξ Q)

/-- **Higher-Order $(v_n, w_n)$ Existence and Uniqueness for Gaussian Coarse-Grained Power Profiles
(Section 4, line 650 & Theorem 3.3)**. -/
theorem exists_unique_higherOrderVWSolution_gaussian {N : ℕ} {L : ℝ} (hL : 0 < L)
    {G B : ℝ} (hGB : G ^ 2 + B ^ 2 ≠ 0) (σ : ℝ) (ξ P Q : Fin N → ℝ) (n : ℕ) (hn : 3 ≤ n) :
    let p := gaussianCoarseGrainedPower σ ξ P
    let q := gaussianCoarseGrainedPower σ ξ Q
    IsHigherOrderVWSolution L G B p q
      (pertS1 L G B p q) (pertVN L G B p q (n - 2)) (pertVN L G B p q (n - 1))
      (pertVN L G B p q n) (pertWN L G B p q n) ∧
    ∀ vn wn : ℝ → ℝ,
      IsHigherOrderVWSolution L G B p q
        (pertS1 L G B p q) (pertVN L G B p q (n - 2)) (pertVN L G B p q (n - 1)) vn wn →
        Set.EqOn vn (pertVN L G B p q n) (Set.Icc 0 L) ∧
        Set.EqOn wn (pertWN L G B p q n) (Set.Icc 0 L) :=
  exists_unique_higherOrderVWSolution hL hGB
    (continuousOn_gaussianCoarseGrainedPower L σ ξ P)
    (continuousOn_gaussianCoarseGrainedPower L σ ξ Q) n hn

/-! ### Section 4.2: Multi-Feeder $\mathcal{L}^2$- and $\mathcal{L}^\infty$-like Error Norms -/

/-- Multi-feeder $\mathcal{L}^2$-like RMS error norm
$|e|_2 := \sqrt{\sum_{j=1}^M \int_0^{L_j} \{e_j(x)\}^2\,dx}$ across $M$ feeders of lengths $L_j$
(Section 4.2, lines 805–809). -/
noncomputable def feederL2ErrorNorm {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin M, ∫ x in (0 : ℝ)..(L j), (e j x) ^ 2)

theorem feederL2ErrorNorm_def {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) :
    feederL2ErrorNorm L e = Real.sqrt (∑ j : Fin M, ∫ x in (0 : ℝ)..(L j), (e j x) ^ 2) := by
  rfl

@[simp, grind =]
theorem feederL2ErrorNorm_apply {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) :
    feederL2ErrorNorm L e = Real.sqrt (∑ j : Fin M, ∫ x in (0 : ℝ)..(L j), (e j x) ^ 2) := by
  rfl

theorem feederL2ErrorNorm_nonneg {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) :
    0 ≤ feederL2ErrorNorm L e :=
  Real.sqrt_nonneg _

theorem feederL2ErrorNorm_zero {M : ℕ} (L : Fin M → ℝ) :
    feederL2ErrorNorm L 0 = 0 := by
  simp

/-- Single-feeder $\mathcal{L}^2$-like RMS error norm
$|e|_2 := \sqrt{\int_0^L \{e(x)\}^2\,dx}$ on $[0, L]$. -/
noncomputable def singleFeederL2ErrorNorm (L : ℝ) (e : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..L, (e x) ^ 2)

theorem singleFeederL2ErrorNorm_def (L : ℝ) (e : ℝ → ℝ) :
    singleFeederL2ErrorNorm L e = Real.sqrt (∫ x in (0 : ℝ)..L, (e x) ^ 2) := by
  rfl

@[simp, grind =]
theorem singleFeederL2ErrorNorm_apply (L : ℝ) (e : ℝ → ℝ) :
    singleFeederL2ErrorNorm L e = Real.sqrt (∫ x in (0 : ℝ)..L, (e x) ^ 2) := by
  rfl

theorem singleFeederL2ErrorNorm_nonneg (L : ℝ) (e : ℝ → ℝ) :
    0 ≤ singleFeederL2ErrorNorm L e :=
  Real.sqrt_nonneg _

theorem singleFeederL2ErrorNorm_zero (L : ℝ) :
    singleFeederL2ErrorNorm L 0 = 0 := by
  simp

/-- Multi-feeder $\mathcal{L}^\infty$-like worst-case error norm
$|e|_\infty := \sup_{j \in \mathrm{Fin}\, M,\, x \in [0, L_j]} |e_j(x)|$ across all feeders
(Section 4.2, lines 805–809). -/
noncomputable def feederLInfErrorNorm {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) : ℝ :=
  sSup (⋃ j : Fin M, (fun x ↦ |e j x|) '' Set.Icc 0 (L j))

theorem feederLInfErrorNorm_def {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) :
    feederLInfErrorNorm L e = sSup (⋃ j : Fin M, (fun x ↦ |e j x|) '' Set.Icc 0 (L j)) := by
  rfl

@[simp, grind =]
theorem feederLInfErrorNorm_apply {M : ℕ} (L : Fin M → ℝ) (e : Fin M → ℝ → ℝ) :
    feederLInfErrorNorm L e = sSup (⋃ j : Fin M, (fun x ↦ |e j x|) '' Set.Icc 0 (L j)) := by
  rfl

theorem feederLInfErrorNorm_nonneg {M : ℕ} (hM : 0 < M) {L : Fin M → ℝ}
    (hL : ∀ j, 0 ≤ L j) (e : Fin M → ℝ → ℝ) :
    0 ≤ feederLInfErrorNorm L e := by
  rw [feederLInfErrorNorm_apply]
  let j0 : Fin M := ⟨0, hM⟩
  refine Real.sSup_nonneg' ⟨|e j0 0|, ?_, abs_nonneg _⟩
  exact Set.mem_iUnion.mpr ⟨j0, 0, Set.left_mem_Icc.mpr (hL j0), rfl⟩

theorem feederLInfErrorNorm_zero {M : ℕ} (hM : 0 < M) {L : Fin M → ℝ}
    (hL : ∀ j, 0 ≤ L j) :
    feederLInfErrorNorm L 0 = 0 := by
  rw [feederLInfErrorNorm_apply]
  have himg : (⋃ j : Fin M, (fun x : ℝ ↦ |(0 : Fin M → ℝ → ℝ) j x|) '' Set.Icc 0 (L j)) =
      {0} := by
    ext y
    simp only [Pi.zero_apply, abs_zero, Set.mem_iUnion, Set.mem_image, Set.mem_Icc,
      exists_and_right, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hy⟩
      exact hy.symm
    · rintro rfl
      let j0 : Fin M := ⟨0, hM⟩
      exact ⟨⟨j0, 0, le_rfl, hL j0⟩, rfl⟩
  rw [himg, csSup_singleton]

theorem abs_le_feederLInfErrorNorm {M : ℕ} {L : Fin M → ℝ} {e : Fin M → ℝ → ℝ}
    (he : ∀ j, ContinuousOn (e j) (Set.Icc 0 (L j))) (j : Fin M) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (L j)) :
    |e j x| ≤ feederLInfErrorNorm L e := by
  rw [feederLInfErrorNorm_apply]
  have hbdd : BddAbove (⋃ k : Fin M, (fun y ↦ |e k y|) '' Set.Icc 0 (L k)) := by
    have hcomp : IsCompact (⋃ k : Fin M, (fun y ↦ |e k y|) '' Set.Icc 0 (L k)) :=
      isCompact_iUnion fun k ↦ isCompact_Icc.image_of_continuousOn (he k).abs
    exact hcomp.bddAbove
  exact le_csSup hbdd (Set.mem_iUnion.mpr ⟨j, x, hx, rfl⟩)

/-- Single-feeder $\mathcal{L}^\infty$-like worst-case error norm
$|e|_\infty := \sup_{x \in [0, L]} |e(x)|$ on $[0, L]$ (Section 4.2, lines 805–809). -/
noncomputable def singleFeederLInfErrorNorm (L : ℝ) (e : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |e x|) '' Set.Icc 0 L)

theorem singleFeederLInfErrorNorm_def (L : ℝ) (e : ℝ → ℝ) :
    singleFeederLInfErrorNorm L e = sSup ((fun x ↦ |e x|) '' Set.Icc 0 L) := by
  rfl

@[simp, grind =]
theorem singleFeederLInfErrorNorm_apply (L : ℝ) (e : ℝ → ℝ) :
    singleFeederLInfErrorNorm L e = sSup ((fun x ↦ |e x|) '' Set.Icc 0 L) := by
  rfl

theorem singleFeederLInfErrorNorm_nonneg {L : ℝ} (hL : 0 ≤ L) (e : ℝ → ℝ) :
    0 ≤ singleFeederLInfErrorNorm L e := by
  rw [singleFeederLInfErrorNorm_apply]
  exact Real.sSup_nonneg' ⟨|e 0|, ⟨0, Set.left_mem_Icc.mpr hL, rfl⟩, abs_nonneg (e 0)⟩

theorem singleFeederLInfErrorNorm_zero {L : ℝ} (hL : 0 ≤ L) :
    singleFeederLInfErrorNorm L 0 = 0 := by
  rw [singleFeederLInfErrorNorm_apply]
  have himg : ((fun x : ℝ ↦ |(0 : ℝ → ℝ) x|) '' Set.Icc 0 L) = {0} := by
    ext y
    simp only [Pi.zero_apply, abs_zero, Set.mem_image, Set.mem_Icc, exists_and_right,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, _⟩, hy⟩
      exact hy.symm
    · rintro rfl
      exact ⟨⟨0, le_rfl, hL⟩, rfl⟩
  rw [himg, csSup_singleton]

theorem abs_le_singleFeederLInfErrorNorm {L : ℝ} {e : ℝ → ℝ}
    (he : ContinuousOn e (Set.Icc 0 L)) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    |e x| ≤ singleFeederLInfErrorNorm L e := by
  rw [singleFeederLInfErrorNorm_apply]
  exact le_csSup (isCompact_Icc.image_of_continuousOn he.abs).bddAbove ⟨x, hx, rfl⟩

/-! ### Section 4.1 & Appendix D: Concrete Feeder Models and Non-Vacuity Witnesses -/

/-- Length $L = 5$ (in km) of the simple distribution feeder model (Section 4.1, lines 658–704). -/
def simpleFeederLength : ℝ := 5

theorem simpleFeederLength_def : simpleFeederLength = 5 := by rfl

theorem simpleFeederLength_pos : 0 < simpleFeederLength := by
  rw [simpleFeederLength_def]
  norm_num

/-- Per-unit conductance $G = 3.881$ of the simple distribution feeder (Appendix D, line 1113). -/
noncomputable def simpleFeederConductance : ℝ := 3881 / 1000

theorem simpleFeederConductance_def : simpleFeederConductance = 3881 / 1000 := by rfl

theorem simpleFeederConductance_pos : 0 < simpleFeederConductance := by
  rw [simpleFeederConductance_def]
  norm_num

/-- Per-unit susceptance $B = 6.856$ of the simple distribution feeder (Appendix D, line 1113). -/
noncomputable def simpleFeederSusceptance : ℝ := 6856 / 1000

theorem simpleFeederSusceptance_def : simpleFeederSusceptance = 6856 / 1000 := by rfl

theorem simpleFeederSusceptance_pos : 0 < simpleFeederSusceptance := by
  rw [simpleFeederSusceptance_def]
  norm_num

theorem simpleFeeder_admittance_sq_pos :
    0 < simpleFeederConductance ^ 2 + simpleFeederSusceptance ^ 2 := by
  have hG := simpleFeederConductance_pos
  have hB := simpleFeederSusceptance_pos
  positivity

/-- Per-unit conductance $G = 2.329$ of the practical residential feeder model
(Appendix D, line 1114). -/
noncomputable def practicalFeederConductance : ℝ := 2329 / 1000

theorem practicalFeederConductance_def : practicalFeederConductance = 2329 / 1000 := by rfl

theorem practicalFeederConductance_pos : 0 < practicalFeederConductance := by
  rw [practicalFeederConductance_def]
  norm_num

/-- Per-unit susceptance $B = 4.113$ of the practical residential feeder model
(Appendix D, line 1114). -/
noncomputable def practicalFeederSusceptance : ℝ := 4113 / 1000

theorem practicalFeederSusceptance_def : practicalFeederSusceptance = 4113 / 1000 := by rfl

theorem practicalFeederSusceptance_pos : 0 < practicalFeederSusceptance := by
  rw [practicalFeederSusceptance_def]
  norm_num

theorem practicalFeeder_admittance_sq_pos :
    0 < practicalFeederConductance ^ 2 + practicalFeederSusceptance ^ 2 := by
  rw [practicalFeederConductance_def, practicalFeederSusceptance_def]
  norm_num

/-- Spatial locations $\xi = (0.5, 1.5, 2.5, 3.5, 4.5)$ (in km) of Load 1, Load 2, EV Station 1,
Load 3, and EV Station 2 along the 5 km simple distribution feeder (Section 4.1, lines 659, 669,
752, Figure 1, and Figure 3). -/
noncomputable def simpleFeederLocations : Fin 5 → ℝ :=
  ![1 / 2, 3 / 2, 5 / 2, 7 / 2, 9 / 2]

theorem simpleFeederLocations_def :
    simpleFeederLocations = ![1 / 2, 3 / 2, 5 / 2, 7 / 2, 9 / 2] := by rfl

theorem simpleFeederLocations_strictMono : StrictMono simpleFeederLocations := by
  intro i j hij
  rw [simpleFeederLocations_def]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

theorem simpleFeederLocations_mem_Ioo (i : Fin 5) :
    simpleFeederLocations i ∈ Set.Ioo 0 simpleFeederLength := by
  rw [simpleFeederLocations_def, simpleFeederLength_def]
  fin_cases i <;> simp <;> norm_num

/-- Active power injections $P = (-0.133, -0.133, -0.200, -0.133, -0.200)$ (in pu) in physical
order along $[0, 5]$ km: Load 1, Load 2, EV Station 1, Load 3, and EV Station 2 (Section 4.1,
lines 674–675, 752, Figure 1, and Figure 3). -/
noncomputable def simpleFeederActivePowers : Fin 5 → ℝ :=
  ![-133 / 1000, -133 / 1000, -200 / 1000, -133 / 1000, -200 / 1000]

theorem simpleFeederActivePowers_def :
    simpleFeederActivePowers =
      ![-133 / 1000, -133 / 1000, -200 / 1000, -133 / 1000, -200 / 1000] := by rfl

theorem simpleFeederTotalActivePower_eq :
    (∑ i : Fin 5, simpleFeederActivePowers i) = -799 / 1000 := by
  rw [simpleFeederActivePowers_def, Fin.sum_univ_five]
  norm_num

/-- Gaussian coarse-grained active power density $p(x)$ of the 5 km simple distribution feeder
model (Section 4.1, line 676). -/
noncomputable def simpleFeederPowerDensity (σ : ℝ) : ℝ → ℝ :=
  gaussianCoarseGrainedPower σ simpleFeederLocations simpleFeederActivePowers

theorem simpleFeederPowerDensity_def (σ : ℝ) :
    simpleFeederPowerDensity σ =
      gaussianCoarseGrainedPower σ simpleFeederLocations simpleFeederActivePowers := by rfl

@[simp, grind =]
theorem simpleFeederPowerDensity_apply (σ x : ℝ) :
    simpleFeederPowerDensity σ x =
      gaussianCoarseGrainedPower σ simpleFeederLocations simpleFeederActivePowers x := by rfl

theorem contDiff_simpleFeederPowerDensity (σ : ℝ) :
    ContDiff ℝ ⊤ (simpleFeederPowerDensity σ) :=
  contDiff_gaussianCoarseGrainedPower σ simpleFeederLocations simpleFeederActivePowers

theorem continuousOn_simpleFeederPowerDensity (σ : ℝ) :
    ContinuousOn (simpleFeederPowerDensity σ) (Set.Icc 0 simpleFeederLength) :=
  continuousOn_gaussianCoarseGrainedPower simpleFeederLength σ
    simpleFeederLocations simpleFeederActivePowers

/-- Concrete instantiation of **Theorem 3.1 (``)** on the 5 km simple feeder
operating under unity power factor ($q = 0$, line 672). -/
theorem simpleFeeder_exists_pos_eps_isNonlinearTPBVSolution (σ : ℝ) :
    ∃ ε > 0, ∃ θ v s w : ℝ → ℝ,
      IsNonlinearTPBVSolution simpleFeederLength
        (constConductance simpleFeederConductance)
        (constSusceptance simpleFeederSusceptance)
        (scaledPower ε (simpleFeederPowerDensity σ))
        (scaledPower ε 0) θ v s w :=
  exists_pos_eps_isNonlinearTPBVSolution simpleFeederLength_pos
    simpleFeeder_admittance_sq_pos.ne'
    (continuousOn_simpleFeederPowerDensity σ) continuousOn_const

/-- Concrete instantiation of **Theorem 3.2 (``)** on the 5 km simple feeder. -/
theorem simpleFeeder_exists_unique_perturbationSolutions_up_to_order4 (σ : ℝ) :
    let L := simpleFeederLength
    let G := simpleFeederConductance
    let B := simpleFeederSusceptance
    let p := simpleFeederPowerDensity σ
    (IsOrder1PerturbationSolution L G B p 0
      (pertTheta1 L G B p 0) (pertV1 L G B p 0) (pertS1 L G B p 0) (pertW1 L G B p 0) ∧
    ∀ θ1 v1 s1 w1 : ℝ → ℝ, IsOrder1PerturbationSolution L G B p 0 θ1 v1 s1 w1 →
      Set.EqOn θ1 (pertTheta1 L G B p 0) (Set.Icc 0 L) ∧
      Set.EqOn v1 (pertV1 L G B p 0) (Set.Icc 0 L) ∧
      Set.EqOn s1 (pertS1 L G B p 0) (Set.Icc 0 L) ∧
      Set.EqOn w1 (pertW1 L G B p 0) (Set.Icc 0 L)) ∧
    (IsOrder2PerturbationSolution L G B p 0
      (pertV1 L G B p 0) (pertS1 L G B p 0)
      (pertTheta2 L G B p 0) (pertV2 L G B p 0) pertS2 (pertW2 L G B p 0) ∧
    ∀ θ2 v2 s2 w2 : ℝ → ℝ,
      IsOrder2PerturbationSolution L G B p 0 (pertV1 L G B p 0) (pertS1 L G B p 0) θ2 v2 s2 w2 →
        Set.EqOn θ2 (pertTheta2 L G B p 0) (Set.Icc 0 L) ∧
        Set.EqOn v2 (pertV2 L G B p 0) (Set.Icc 0 L) ∧
        Set.EqOn s2 pertS2 (Set.Icc 0 L) ∧
        Set.EqOn w2 (pertW2 L G B p 0) (Set.Icc 0 L)) ∧
    (IsOrder3PerturbationSolution L G B p 0
      (pertV1 L G B p 0) (pertS1 L G B p 0) (pertV2 L G B p 0)
      (pertTheta3 L G B p 0) (pertV3 L G B p 0) pertS3 (pertW3 L G B p 0) ∧
    ∀ θ3 v3 s3 w3 : ℝ → ℝ,
      IsOrder3PerturbationSolution L G B p 0
        (pertV1 L G B p 0) (pertS1 L G B p 0) (pertV2 L G B p 0) θ3 v3 s3 w3 →
        Set.EqOn θ3 (pertTheta3 L G B p 0) (Set.Icc 0 L) ∧
        Set.EqOn v3 (pertV3 L G B p 0) (Set.Icc 0 L) ∧
        Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧
        Set.EqOn w3 (pertW3 L G B p 0) (Set.Icc 0 L)) ∧
    (IsOrder4PerturbationSolution L G B p 0
      (pertV1 L G B p 0) (pertS1 L G B p 0) (pertV2 L G B p 0) (pertV3 L G B p 0)
      (pertTheta4 L G B p 0) (pertV4 L G B p 0) pertS4 (pertW4 L G B p 0) ∧
    ∀ θ4 v4 s4 w4 : ℝ → ℝ,
      IsOrder4PerturbationSolution L G B p 0
        (pertV1 L G B p 0) (pertS1 L G B p 0) (pertV2 L G B p 0) (pertV3 L G B p 0)
        θ4 v4 s4 w4 →
        Set.EqOn θ4 (pertTheta4 L G B p 0) (Set.Icc 0 L) ∧
        Set.EqOn v4 (pertV4 L G B p 0) (Set.Icc 0 L) ∧
        Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧
        Set.EqOn w4 (pertW4 L G B p 0) (Set.Icc 0 L)) :=
  exists_unique_perturbationSolutions_up_to_order4 simpleFeederLength_pos
    simpleFeeder_admittance_sq_pos.ne'
    (continuousOn_simpleFeederPowerDensity σ) continuousOn_const

/-- Concrete instantiation of **Theorem 3.3 (``)** on the 5 km simple feeder. -/
theorem simpleFeeder_exists_unique_higherOrderVWSolution (σ : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    let L := simpleFeederLength
    let G := simpleFeederConductance
    let B := simpleFeederSusceptance
    let p := simpleFeederPowerDensity σ
    IsHigherOrderVWSolution L G B p 0
      (pertS1 L G B p 0) (pertVN L G B p 0 (n - 2)) (pertVN L G B p 0 (n - 1))
      (pertVN L G B p 0 n) (pertWN L G B p 0 n) ∧
    ∀ vn wn : ℝ → ℝ,
      IsHigherOrderVWSolution L G B p 0
        (pertS1 L G B p 0) (pertVN L G B p 0 (n - 2)) (pertVN L G B p 0 (n - 1)) vn wn →
        Set.EqOn vn (pertVN L G B p 0 n) (Set.Icc 0 L) ∧
        Set.EqOn wn (pertWN L G B p 0 n) (Set.Icc 0 L) :=
  exists_unique_higherOrderVWSolution simpleFeederLength_pos
    simpleFeeder_admittance_sq_pos.ne'
    (continuousOn_simpleFeederPowerDensity σ) continuousOn_const n hn

/-- Section 4.1 EV-charging split (``, line 748) on the 5 km simple feeder:
splitting $\varepsilon = \varepsilon_{\mathrm{ev}} + \varepsilon_{\mathrm{load}}$ with
$\varepsilon_{\mathrm{ev}} = 0.4 \varepsilon$ and $\varepsilon_{\mathrm{load}} = 0.6 \varepsilon$
decomposes the 4th-order asymptotic voltage profile into the load-only baseline plus the 4th-order
conditioned EV charging impact. -/
theorem simpleFeeder_ev_load_split (σ ε x : ℝ) :
    asympV simpleFeederLength simpleFeederConductance simpleFeederSusceptance
      (simpleFeederPowerDensity σ) 0 4 ε x =
      asympV simpleFeederLength simpleFeederConductance simpleFeederSusceptance
        (simpleFeederPowerDensity σ) 0 4 (3 / 5 * ε) x +
      evConditionedVoltageImpact4 simpleFeederLength simpleFeederConductance
        simpleFeederSusceptance (simpleFeederPowerDensity σ) 0 (2 / 5 * ε) (3 / 5 * ε) x := by
  have hsplit : ε = 2 / 5 * ε + 3 / 5 * ε := by ring
  conv_lhs => rw [hsplit]
  exact asympV_four_add_eq_load_add_evImpact4 simpleFeederLength simpleFeederConductance
    simpleFeederSusceptance (simpleFeederPowerDensity σ) 0 (2 / 5 * ε) (3 / 5 * ε) x

/-- Intended-domain joint non-vacuity check on the 5 km simple feeder with Gaussian width
$\sigma = 1/10 > 0$: the power density is strictly negative everywhere on $[0, 5]$, and Theorem 3.1
yields a genuinely nontrivial $C^1([0, 5])$ solution whose ancillary derivative $s'(0) \neq 0$
(so $s$ is not identically zero). -/
theorem simpleFeeder_nontrivial_nonlinearTPBVSolution :
    ∃ ε > 0, ∃ θ v s w : ℝ → ℝ,
      IsNonlinearTPBVSolution simpleFeederLength
        (constConductance simpleFeederConductance)
        (constSusceptance simpleFeederSusceptance)
        (scaledPower ε (simpleFeederPowerDensity (1 / 10)))
        (scaledPower ε 0) θ v s w ∧
      derivWithin s (Set.Icc 0 simpleFeederLength) 0 < 0 := by
  rcases simpleFeeder_exists_pos_eps_isNonlinearTPBVSolution (1 / 10) with
    ⟨ε, hε, θ, v, s, w, hsol⟩
  refine ⟨ε, hε, θ, v, s, w, hsol, ?_⟩
  have hode := ((isNonlinearODESolution_iff ..).1 ((isNonlinearTPBVSolution_iff ..).1 hsol).1)
  have hds := hode.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, simpleFeederLength_pos.le⟩
  rw [hds]
  simp only [constSusceptance_apply, constConductance_apply, scaledPower_apply, Pi.zero_apply,
    mul_zero, sub_zero]
  have hp_neg : simpleFeederPowerDensity (1 / 10) 0 < 0 := by
    rw [simpleFeederPowerDensity_apply, gaussianCoarseGrainedPower_apply, Fin.sum_univ_five]
    have hpos : ∀ i : Fin 5, 0 < gaussianKernel (1 / 10) (simpleFeederLocations i) 0 := fun i ↦
      gaussianKernel_pos (by norm_num) _ _
    simp only [simpleFeederActivePowers_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3; have h4 := hpos 4
    linarith
  have hB : 0 < simpleFeederSusceptance := simpleFeederSusceptance_pos
  have hY : 0 < simpleFeederConductance ^ 2 + simpleFeederSusceptance ^ 2 :=
    simpleFeeder_admittance_sq_pos
  have hnum : simpleFeederSusceptance * (ε * simpleFeederPowerDensity (1 / 10) 0) < 0 :=
    mul_neg_of_pos_of_neg hB (mul_neg_of_pos_of_neg hε hp_neg)
  exact div_neg_of_neg_of_pos hnum hY

end Papers.arxiv_2101_09945
