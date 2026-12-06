module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond J. Higham, Henry-Louis de
   Kergorlay, "Mean Field Analysis of Hypergraph Contagion Models", arXiv:2108.05451,
   https://arxiv.org/abs/2108.05451. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05451.Defs
public import PaperLib.Analysis.ODE.NonlinearComparison
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.JumpChain

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exact SIS Hypergraph CTMC, Kolmogorov Forward Equation, ODI Comparison, and Extinction Time

Formalization of Sections 3--4 and Section 6 (`\label{thm:exact_concave_decay}`, Corollary 6.1) of
Higham and de Kergorlay (`arXiv:2108.05451`) on canonical `ProbabilityTheory.IsMarkovJumpProcess`,
`Matrix.IsMarkovGenerator`, `ProbabilityTheory.jumpGenerator`, `ODE.boxCube`, and `Hypergraph V`
carriers:

1. **SIS hypergraph CTMC kernel & generator (`sisRateKernel`, `sisGeneratorMatrix`)**:
   single-vertex flip dynamics on `V → Bool` with recovery rate `δ` and hyperedge infection rate
   `infectionRate H β f x i`, proof of `Matrix.IsMarkovGenerator`, absorption at the all-healthy
   state `fun _ ↦ false`, and generator action on vertex indicators `coordInd i`.
2. **Kolmogorov forward equation & repaired linear exponential decay (`expectedInfection`,
   `hasDerivWithinAt_expectedInfection`, `thm_vanishing_exact_linear`)**: exact derivative
   `dp_i/dt = E[(1 - X_i(t)) λ_i(X(t))] - δ p_i(t)` (retaining the true correlation without the
   mean-field decoupling in Eqs. (3.1)/(4.1)), linear upper differential inequality
   `dp_i/dt ≤ β c_f (W p(t))_i - δ p_i(t)`, and global `L²` exponential vanishing when
   `β c_f λ(W) < δ`.
3. **Scalar and cooperative ODE comparison (`thm_odi`, `thm_odi_system_forward`,
   `thm_vanishing_upper_boxCube`)**: faithful Lipschitz scalar comparison, forward Kamke--Müller
   comparison on `ODE.boxCube V 0 1` under `ODE.IsEuclideanQuasimonotoneOn`, and global `[0, ∞)`
   existence, cube invariance, and exponential decay for `upperField (coMembershipMatrix H) β δ c`.
4. **Concave CTMC survival decay and extinction time (`thm_exact_concave_decay`, `extinctionTime`,
   `cor_exact_extinction_time`)**: exponential tail bound `P(∑ X_i(t) > 0) ≤ n i₀ exp((β f(1) λ(W)
   - δ) t)` (`\label{thm:exact_concave_decay}`), almost-sure absorption at `fun _ ↦ false`,
   layer-cake integrability of `extinctionTime`, and expected extinction time bound
   `(1 + log n) / (δ - β f(1) λ(W))` (Section 6 corollary), proved under standard Lean axioms.

All declarations live strictly in `namespace Papers.arxiv_2108_05451`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Hypergraph Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_05451

section GeneratorAndIndicators

variable {V : Type*}

/-- Flip the infection status of vertex `i` in state `x : V → Bool`. -/
@[expose] def sisFlipState [DecidableEq V] (x : V → Bool) (i : V) : V → Bool :=
  Function.update x i (!x i)

theorem sisFlipState_def [DecidableEq V] (x : V → Bool) (i : V) :
    sisFlipState x i = Function.update x i (!x i) := rfl

@[simp]
theorem sisFlipState_self [DecidableEq V] (x : V → Bool) (i : V) :
    sisFlipState x i i = !x i := by simp [sisFlipState_def]

@[simp]
theorem sisFlipState_of_ne [DecidableEq V] (x : V → Bool) {i j : V} (hij : j ≠ i) :
    sisFlipState x i j = x j := by simp [sisFlipState_def, hij]

theorem sisFlipState_ne_self [DecidableEq V] (x : V → Bool) (i : V) :
    sisFlipState x i ≠ x := fun h ↦
  Bool.not_ne_self (x i) (by simpa [sisFlipState_self] using congrFun h i)

theorem sisFlipState_injective [DecidableEq V] (x : V → Bool) :
    Function.Injective (sisFlipState x) := fun i j hij ↦ by
  by_contra hne
  have h1 := congrFun hij i
  rw [sisFlipState_self, sisFlipState_of_ne x hne] at h1
  exact Bool.not_ne_self (x i) h1

/-- Vertex infection indicator `1` if `x i = true` and `0` otherwise. -/
@[expose] def coordInd (i : V) (x : V → Bool) : ℝ :=
  if x i then 1 else 0

theorem coordInd_def (i : V) (x : V → Bool) :
    coordInd i x = if x i then 1 else 0 := rfl

@[simp]
theorem coordInd_true {i : V} {x : V → Bool} (hx : x i = true) :
    coordInd i x = 1 := by rw [coordInd_def, hx]; rfl

@[simp]
theorem coordInd_false {i : V} {x : V → Bool} (hx : x i = false) :
    coordInd i x = 0 := by rw [coordInd_def, hx]; rfl

theorem coordInd_nonneg (i : V) (x : V → Bool) : 0 ≤ coordInd i x := by
  cases hx : x i <;> simp [hx]

theorem coordInd_le_one (i : V) (x : V → Bool) : coordInd i x ≤ 1 := by
  cases hx : x i <;> simp [hx]

@[simp]
theorem coordInd_sisFlipState_self [DecidableEq V] (x : V → Bool) (i : V) :
    coordInd i (sisFlipState x i) = 1 - coordInd i x := by
  cases hx : x i <;> simp [hx]

@[simp]
theorem coordInd_sisFlipState_of_ne [DecidableEq V] (x : V → Bool) {i j : V} (hij : i ≠ j) :
    coordInd i (sisFlipState x j) = coordInd i x := by
  rw [coordInd_def, coordInd_def, sisFlipState_of_ne x hij]

/-- Single-vertex transition rate kernel `q(x, y)` for the SIS hypergraph CTMC on `V → Bool`. -/
@[expose] def sisRateKernel [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (x y : V → Bool) : ℝ :=
  ∑ i : V, if y = sisFlipState x i then (if x i then δ else infectionRate H β f x i) else 0

theorem sisRateKernel_def [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (x y : V → Bool) :
    sisRateKernel H β δ f x y = ∑ i : V,
      if y = sisFlipState x i then (if x i then δ else infectionRate H β f x i) else 0 := rfl

@[simp]
theorem sisRateKernel_apply_flip [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (x : V → Bool) (i : V) :
    sisRateKernel H β δ f x (sisFlipState x i) =
      if x i then δ else infectionRate H β f x i := by
  rw [sisRateKernel_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right_iff.mpr fun heq ↦ (hji (sisFlipState_injective x heq.symm)).elim
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

@[simp]
theorem sisRateKernel_diag [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (x : V → Bool) : sisRateKernel H β δ f x x = 0 :=
  Finset.sum_eq_zero fun i _ ↦
    ite_eq_right_iff.mpr fun heq ↦ (sisFlipState_ne_self x i heq.symm).elim

theorem sisRateKernel_nonneg [Fintype V] [DecidableEq V] (H : Hypergraph V) {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (x y : V → Bool) :
    0 ≤ sisRateKernel H β δ f x y := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hδ
  · exact infectionRate_nonneg H hβ hf x i
  · exact le_rfl

theorem sisRateKernel_hasNonnegOffDiag [Fintype V] [DecidableEq V] (H : Hypergraph V) {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ProbabilityTheory.HasNonnegOffDiag (sisRateKernel H β δ f) :=
  fun x y _ ↦ sisRateKernel_nonneg H hβ hδ hf x y

/-- Conservative Markov generator matrix `Q` for the SIS hypergraph CTMC on `V → Bool`. -/
@[expose] def sisGeneratorMatrix [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  ProbabilityTheory.jumpRateMatrix (sisRateKernel H β δ f)

theorem sisGeneratorMatrix_def [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) :
    sisGeneratorMatrix H β δ f = ProbabilityTheory.jumpRateMatrix (sisRateKernel H β δ f) := rfl

theorem sisGeneratorMatrix_isMarkovGenerator [Fintype V] [DecidableEq V] (H : Hypergraph V)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    (sisGeneratorMatrix H β δ f).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff _).mpr
    (sisRateKernel_hasNonnegOffDiag H hβ hδ hf)

theorem sisGeneratorMatrix_zero_state_row [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (β δ : ℝ) {f : ℕ → ℝ} (hf0 : f 0 = 0) (y : V → Bool) :
    sisGeneratorMatrix H β δ f (fun _ ↦ false) y = 0 := by
  have hker : ∀ z : V → Bool, sisRateKernel H β δ f (fun _ ↦ false) z = 0 := fun z ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with _ h2
    · cases h2
    · exact infectionRate_zero_state H β hf0 i
    · rfl
  rw [sisGeneratorMatrix_def, ProbabilityTheory.jumpRateMatrix_def]
  split_ifs <;> simp [hker]

theorem sisGeneratorMatrix_zero_state_diag [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (β δ : ℝ) {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    sisGeneratorMatrix H β δ f (fun _ ↦ false) (fun _ ↦ false) = 0 :=
  sisGeneratorMatrix_zero_state_row H β δ hf0 (fun _ ↦ false)

theorem jumpGenerator_sisRateKernel [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (g : (V → Bool) → ℝ) (x : V → Bool) :
    ProbabilityTheory.jumpGenerator (sisRateKernel H β δ f) g x =
      ∑ i : V, (if x i then δ else infectionRate H β f x i) * (g (sisFlipState x i) - g x) := by
  rw [ProbabilityTheory.jumpGenerator_apply]
  simp_rw [sisRateKernel_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (sisFlipState x i)]
  · simp
  · intro y _ hy
    rw [ite_eq_right_iff.mpr (fun heq ↦ (hy heq).elim), zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

theorem jumpGenerator_sisRateKernel_coordInd [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (β δ : ℝ) (f : ℕ → ℝ) (i : V) (x : V → Bool) :
    ProbabilityTheory.jumpGenerator (sisRateKernel H β δ f) (coordInd i) x =
      (1 - coordInd i x) * infectionRate H β f x i - δ * coordInd i x := by
  rw [jumpGenerator_sisRateKernel, Finset.sum_eq_single i]
  · cases hx : x i <;> simp [hx]
  · intro j _ hji
    rw [coordInd_sisFlipState_of_ne x (Ne.symm hji), sub_self, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

end GeneratorAndIndicators

section ExactForwardAndLinearVanishing

private lemma measurable_of_finite_singleton {S α : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace α] (f : S → α) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma norm_le_exp_of_coMembership_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c)
    {p p' : ℝ → EuclideanSpace ℝ V} (hp_cont : ContinuousOn p (Ici 0))
    (hp_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt p (p' s) (Ici 0) s)
    (hp_nonneg : ∀ s ≥ (0 : ℝ), ∀ i : V, 0 ≤ p s i)
    (hp_ineq : ∀ s ≥ (0 : ℝ), ∀ i : V,
      p' s i ≤ β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i - δ * p s i)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖p t‖ ≤ ‖p 0‖ *
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) := by
  let Vly : ℝ → ℝ := fun s ↦ ‖p s‖ ^ 2
  let Vly' : ℝ → ℝ := fun s ↦ 2 * ⟪p s, p' s⟫
  let lam : ℝ := 2 * (δ - β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Vly (Vly' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq ((hp_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs))
  have hV_le : ∀ s ∈ Ici (0 : ℝ), Vly' s ≤ -lam * Vly s := fun s hs ↦ by
    have h1 : ⟪p s, p' s⟫ ≤
        ∑ i : V, p s i * (β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i - δ * p s i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm (p' s i) (p s i)]
      exact mul_le_mul_of_nonneg_left (hp_ineq s hs i) (hp_nonneg s hs i)
    have h2 : ∑ i : V, p s i * (β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i - δ * p s i) =
        β * c * ⟪p s, (coMembershipMatrix H).toEuclideanLin (p s)⟫ - δ * ‖p s‖ ^ 2 := by
      have hlin : ⟪p s, (coMembershipMatrix H).toEuclideanLin (p s)⟫ =
          ∑ i : V, p s i * (coMembershipMatrix H *ᵥ (p s).ofLp) i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
      have hnorm : ‖p s‖ ^ 2 = ∑ i : V, p s i * p s i := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ sq (p s i)
      rw [hlin, hnorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hray := (coMembershipMatrix_isHermitian H).re_inner_le_maxEigenvalue_mul_norm_sq (p s)
    rw [RCLike.re_to_real] at hray
    have h3 := mul_le_mul_of_nonneg_left hray (mul_nonneg hβ hc)
    dsimp only [Vly', Vly, lam]
    linarith
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (hp_cont.norm.pow 2) hVd hV_le ht
  rw [sub_zero] at hgr
  change ‖p t‖ ^ 2 ≤ ‖p 0‖ ^ 2 * Real.exp (-lam * t) at hgr
  have hsq : ‖p t‖ ^ 2 ≤
      (‖p 0‖ *
        Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ^ 2 := by
    have hexp : Real.exp (-lam * t) =
        (Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [lam]; ring
    simpa only [mul_pow, hexp] using hgr
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at hsqrt

private lemma integral_eval_eq_sum_jumpSemigroup {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] {P : Measure Ω}
    {X : ℝ≥0 → Ω → S} {ν : Measure S} {q : S → S → ℝ}
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (ProbabilityTheory.jumpRateMatrix q))
    (t : ℝ≥0) (g : S → ℝ) :
    ∫ ω, g (X t ω) ∂P =
      ∑ x₀ : S, ν.real {x₀} * ProbabilityTheory.jumpSemigroup q (t : ℝ) g x₀ := by
  rw [hX.integral_eval_eq t g, ← Matrix.exp_smul_jumpRateMatrix_mulVec q (t : ℝ) g]
  exact (Matrix.dotProduct_mulVec (fun x₀ ↦ ν.real {x₀})
    (NormedSpace.exp ((t : ℝ) • ProbabilityTheory.jumpRateMatrix q)) g).symm

private lemma hasDerivAt_sum_jumpSemigroup {S : Type*} [Fintype S] [MeasurableSpace S]
    (ν : Measure S) (q : S → S → ℝ) (g : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ x₀ : S, ν.real {x₀} * ProbabilityTheory.jumpSemigroup q s g x₀)
      (∑ x₀ : S, ν.real {x₀} *
        ProbabilityTheory.jumpSemigroup q t (ProbabilityTheory.jumpGenerator q g) x₀) t :=
  HasDerivAt.fun_sum fun x₀ _ ↦
    (ProbabilityTheory.hasDerivAt_jumpSemigroup_backward q g x₀ t).const_mul (ν.real {x₀})

private lemma continuousOn_and_hasDerivWithinAt_integral_eval {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] {P : Measure Ω}
    {X : ℝ≥0 → Ω → S} {ν : Measure S} {q : S → S → ℝ}
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (ProbabilityTheory.jumpRateMatrix q))
    (g : S → ℝ) :
    ContinuousOn (fun s : ℝ ↦ ∫ ω, g (X s.toNNReal ω) ∂P) (Ici 0) ∧
      ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, g (X s.toNNReal ω) ∂P)
          (∫ ω, ProbabilityTheory.jumpGenerator q g (X t.toNNReal ω) ∂P) (Ici 0) t := by
  let Φ : ℝ → ℝ := fun s ↦ ∑ x₀ : S, ν.real {x₀} * ProbabilityTheory.jumpSemigroup q s g x₀
  have hΦ_eq : ∀ s ∈ Ici (0 : ℝ), ∫ ω, g (X s.toNNReal ω) ∂P = Φ s := fun s hs ↦ by
    have hcoe : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
    simpa only [Φ, hcoe] using integral_eval_eq_sum_jumpSemigroup hX s.toNNReal g
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_sum_jumpSemigroup ν q g s).continuousAt
  refine ⟨hΦ_cont.continuousOn.congr hΦ_eq, fun t ht ↦ ?_⟩
  have hd : HasDerivWithinAt Φ
      (∑ x₀ : S, ν.real {x₀} *
        ProbabilityTheory.jumpSemigroup q t (ProbabilityTheory.jumpGenerator q g) x₀)
      (Ici 0) t := (hasDerivAt_sum_jumpSemigroup ν q g t).hasDerivWithinAt
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  have hderiv_eq :
      ∑ x₀ : S, ν.real {x₀} *
          ProbabilityTheory.jumpSemigroup q t (ProbabilityTheory.jumpGenerator q g) x₀ =
        ∫ ω, ProbabilityTheory.jumpGenerator q g (X t.toNNReal ω) ∂P := by
    simpa only [hcoe] using
      (integral_eval_eq_sum_jumpSemigroup hX t.toNNReal
        (ProbabilityTheory.jumpGenerator q g)).symm
  rw [← hderiv_eq]
  exact hd.congr hΦ_eq (hΦ_eq t ht)

section ExpectedInfectionAPI

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- Marginal expected infection vector `p(t) = (E[X_i(t)])_{i ∈ V}` at time `t.toNNReal`. -/
@[expose] def expectedInfection (P : Measure Ω) (X : ℝ≥0 → Ω → (V → Bool))
    (t : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i ↦ ∫ ω, coordInd i (X t.toNNReal ω) ∂P)

theorem expectedInfection_def (P : Measure Ω) (X : ℝ≥0 → Ω → (V → Bool))
    (t : ℝ) :
    expectedInfection P X t = WithLp.toLp 2 (fun i ↦ ∫ ω, coordInd i (X t.toNNReal ω) ∂P) := rfl

@[simp]
theorem expectedInfection_apply (P : Measure Ω) (X : ℝ≥0 → Ω → (V → Bool))
    (t : ℝ) (i : V) :
    expectedInfection P X t i = ∫ ω, coordInd i (X t.toNNReal ω) ∂P := rfl

private lemma integrable_coordInd [Finite V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → (V → Bool)} (hX : ∀ s : ℝ≥0, Measurable (X s)) (s : ℝ≥0) (i : V) :
    Integrable (fun ω ↦ coordInd i (X s ω)) P :=
  Integrable.of_bound
    ((measurable_of_finite_singleton (coordInd i)).comp (hX s)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (coordInd_nonneg i _)]
      exact coordInd_le_one i _)

theorem expectedInfection_eq_probReal [Finite V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    (hX : ∀ s : ℝ≥0, Measurable (X s)) (t : ℝ) (i : V) :
    expectedInfection P X t i = P.real {ω | X t.toNNReal ω i = true} := by
  have hmeas : MeasurableSet {ω | X t.toNNReal ω i = true} :=
    (hX t.toNNReal) (Set.toFinite {x : V → Bool | x i = true}).measurableSet
  have hind : (fun ω ↦ coordInd i (X t.toNNReal ω)) =
      Set.indicator {ω | X t.toNNReal ω i = true} 1 := by
    ext ω
    by_cases h : X t.toNNReal ω i = true
    · simp [h]
    · have hf : X t.toNNReal ω i = false := Bool.eq_false_iff.mpr h
      simp [hf]
  rw [expectedInfection_apply, hind, integral_indicator_one hmeas]

theorem expectedInfection_mem_boxCube [Finite V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → (V → Bool)} (hX : ∀ s : ℝ≥0, Measurable (X s)) (t : ℝ) :
    expectedInfection P X t ∈ ODE.boxCube V 0 1 := fun i ↦ by
  rw [expectedInfection_eq_probReal hX t i]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

end ExpectedInfectionAPI

theorem infectionRate_le_mul_coMembership {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) {β c : ℝ} (hβ : 0 ≤ β) {f : ℕ → ℝ}
    (hfc : ∀ h ∈ activeEdges H, ∀ m ≤ h.card, f m ≤ c * (m : ℝ)) (x : V → Bool) (i : V) :
    infectionRate H β f x i ≤
      β * c * ∑ j : V, coMembershipMatrix H i j * coordInd j x := by
  rw [infectionRate_def]
  have h1 : ∀ h ∈ activeEdges H,
      incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0) ≤
        c * ∑ j ∈ h, incidenceEntry i h * coordInd j x := fun h hh ↦ by
    have hm_le : (∑ j ∈ h, if x j then (1 : ℕ) else 0) ≤ h.card := by
      calc ∑ j ∈ h, (if x j then (1 : ℕ) else 0)
          ≤ ∑ _j ∈ h, (1 : ℕ) := Finset.sum_le_sum fun j _ ↦ by cases x j <;> decide
        _ = h.card := by simp
    have hnat : ((∑ j ∈ h, if x j then (1 : ℕ) else 0 : ℕ) : ℝ) = ∑ j ∈ h, coordInd j x := by
      push_cast; refine Finset.sum_congr rfl fun j _ ↦ by cases hx : x j <;> simp [hx]
    have hf_le : f (∑ j ∈ h, if x j then 1 else 0) ≤ c * ∑ j ∈ h, coordInd j x := by
      simpa only [hnat] using hfc h hh _ hm_le
    calc incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0)
        ≤ incidenceEntry i h * (c * ∑ j ∈ h, coordInd j x) :=
          mul_le_mul_of_nonneg_left hf_le (incidenceEntry_nonneg i h)
      _ = c * ∑ j ∈ h, incidenceEntry i h * coordInd j x := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0) ≤
      c * ∑ j : V, coMembershipMatrix H i j * coordInd j x := by
    calc ∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0)
        ≤ ∑ h ∈ activeEdges H, c * ∑ j ∈ h, incidenceEntry i h * coordInd j x :=
          Finset.sum_le_sum h1
      _ = c * ∑ h ∈ activeEdges H, ∑ j ∈ h, incidenceEntry i h * coordInd j x := by
          rw [Finset.mul_sum]
      _ = c * ∑ h ∈ activeEdges H, ∑ j : V,
            (incidenceEntry i h * incidenceEntry j h) * coordInd j x := by
          congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
          have hsub : h = Finset.univ.filter (fun j ↦ j ∈ h) := by ext j; simp
          conv_lhs => rw [hsub]
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ h <;> simp [hj]
      _ = c * ∑ j : V, coMembershipMatrix H i j * coordInd j x := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [coMembershipMatrix_apply, Finset.sum_mul]
  calc β * ∑ h ∈ activeEdges H, incidenceEntry i h * f (∑ j ∈ h, if x j then 1 else 0)
      ≤ β * (c * ∑ j : V, coMembershipMatrix H i j * coordInd j x) :=
        mul_le_mul_of_nonneg_left h2 hβ
    _ = β * c * ∑ j : V, coMembershipMatrix H i j * coordInd j x := by ring

section KolmogorovAndLinearVanishing

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
  [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]

omit [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)] in
private lemma expectedInfection_eq_sum_single (P : Measure Ω) (X : ℝ≥0 → Ω → (V → Bool))
    (s : ℝ) :
    expectedInfection P X s =
      ∑ i : V, expectedInfection P X s i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem hasDerivWithinAt_expectedInfection_coord {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℕ → ℝ}
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f))
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivWithinAt (fun s ↦ expectedInfection P X s i)
      (∫ ω, ((1 - coordInd i (X t.toNNReal ω)) * infectionRate H β f (X t.toNNReal ω) i -
        δ * coordInd i (X t.toNNReal ω)) ∂P) (Ici 0) t := by
  have hd := (continuousOn_and_hasDerivWithinAt_integral_eval hX (coordInd i)).2 t ht
  simpa only [expectedInfection_apply, jumpGenerator_sisRateKernel_coordInd] using hd

/-- Exact non-decoupled Kolmogorov forward equation for `expectedInfection P X`:
`dp_i/dt = E[(1 - X_i(t)) λ_i(X(t))] - δ p_i(t)`. Unlike Eqs. (3.1)/(4.1) of
`arXiv:2108.05451`, `(1 - X_i(t))` and `λ_i(X(t))` remain inside the same expectation. -/
theorem expectedInfection_nonDecoupling_deriv_eq {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℕ → ℝ}
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f))
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivWithinAt (fun s ↦ expectedInfection P X s i)
      ((∫ ω, (1 - coordInd i (X t.toNNReal ω)) * infectionRate H β f (X t.toNNReal ω) i ∂P) -
        δ * expectedInfection P X t i) (Ici 0) t := by
  have := hX.isProbabilityMeasure
  let g : (V → Bool) → ℝ := fun x ↦ (1 - coordInd i x) * infectionRate H β f x i
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : V → Bool, ‖g x‖ ≤ C :=
    ⟨Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖g x‖),
      fun x ↦ Finset.le_sup' (fun y ↦ ‖g y‖) (Finset.mem_univ x)⟩
  have hint1 : Integrable (fun ω ↦ g (X t.toNNReal ω)) P := Integrable.of_bound
    ((measurable_of_finite_singleton g).comp (hX.measurable_eval t.toNNReal)).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun ω ↦ hC _)
  have hint2 : Integrable (fun ω ↦ δ * coordInd i (X t.toNNReal ω)) P :=
    (integrable_coordInd hX.measurable_eval t.toNNReal i).const_mul δ
  have hd := hasDerivWithinAt_expectedInfection_coord H hX ht i
  rwa [integral_sub hint1 hint2, integral_const_mul] at hd

theorem hasDerivWithinAt_expectedInfection {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℕ → ℝ}
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (expectedInfection P X)
      (WithLp.toLp 2 fun i ↦
        ∫ ω, ((1 - coordInd i (X t.toNNReal ω)) * infectionRate H β f (X t.toNNReal ω) i -
          δ * coordInd i (X t.toNNReal ω)) ∂P) (Ici 0) t := by
  have hsum : expectedInfection P X =
      fun s ↦ ∑ i : V, expectedInfection P X s i • EuclideanSpace.single i (1 : ℝ) :=
    funext (expectedInfection_eq_sum_single P X)
  have hd : HasDerivWithinAt
      (fun s ↦ ∑ i : V, expectedInfection P X s i • EuclideanSpace.single i (1 : ℝ))
      (∑ i : V, (∫ ω, ((1 - coordInd i (X t.toNNReal ω)) *
          infectionRate H β f (X t.toNNReal ω) i - δ * coordInd i (X t.toNNReal ω)) ∂P) •
        EuclideanSpace.single i (1 : ℝ)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_expectedInfection_coord H hX ht i).smul_const _
  rw [← hsum] at hd
  refine hd.congr_deriv ?_
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem continuousOn_expectedInfection {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℕ → ℝ}
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f)) :
    ContinuousOn (expectedInfection P X) (Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_expectedInfection H hX ht).continuousWithinAt

theorem expectedInfection_deriv_le_linear {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) {f : ℕ → ℝ}
    (hf : ∀ m, 0 ≤ f m) (hfc : ∀ h ∈ activeEdges H, ∀ m ≤ h.card, f m ≤ c * (m : ℝ))
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f))
    {t : ℝ} (i : V) :
    ∫ ω, ((1 - coordInd i (X t.toNNReal ω)) * infectionRate H β f (X t.toNNReal ω) i -
        δ * coordInd i (X t.toNNReal ω)) ∂P ≤
      β * c * (coMembershipMatrix H *ᵥ (expectedInfection P X t).ofLp) i -
        δ * expectedInfection P X t i := by
  have := hX.isProbabilityMeasure
  let s := t.toNNReal
  have hpt : ∀ ω : Ω,
      (1 - coordInd i (X s ω)) * infectionRate H β f (X s ω) i - δ * coordInd i (X s ω) ≤
        β * c * (∑ j : V, coMembershipMatrix H i j * coordInd j (X s ω)) -
          δ * coordInd i (X s ω) := fun ω ↦ by
    have hmul : (1 - coordInd i (X s ω)) * infectionRate H β f (X s ω) i ≤
        infectionRate H β f (X s ω) i :=
      mul_le_of_le_one_left (infectionRate_nonneg H hβ hf (X s ω) i)
        (sub_le_self _ (coordInd_nonneg i _))
    linarith [infectionRate_le_mul_coMembership H hβ hfc (X s ω) i]
  let g : (V → Bool) → ℝ := fun x ↦
    (1 - coordInd i x) * infectionRate H β f x i - δ * coordInd i x
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : V → Bool, ‖g x‖ ≤ C :=
    ⟨Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖g x‖),
      fun x ↦ Finset.le_sup' (fun y ↦ ‖g y‖) (Finset.mem_univ x)⟩
  have hint_lhs : Integrable (fun ω ↦ g (X s ω)) P := Integrable.of_bound
    ((measurable_of_finite_singleton g).comp (hX.measurable_eval s)).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun ω ↦ hC _)
  have hint_sum : Integrable (fun ω ↦ ∑ j : V, coMembershipMatrix H i j * coordInd j (X s ω)) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_coordInd hX.measurable_eval s j).const_mul (coMembershipMatrix H i j)
  have hint_rhs : Integrable (fun ω ↦
      β * c * (∑ j : V, coMembershipMatrix H i j * coordInd j (X s ω)) -
        δ * coordInd i (X s ω)) P :=
    (hint_sum.const_mul (β * c)).sub ((integrable_coordInd hX.measurable_eval s i).const_mul δ)
  have hmono := integral_mono hint_lhs hint_rhs hpt
  refine hmono.trans_eq ?_
  rw [integral_sub (hint_sum.const_mul _)
      ((integrable_coordInd hX.measurable_eval s i).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦
      (integrable_coordInd hX.measurable_eval s j).const_mul (coMembershipMatrix H i j)]
  simp only [integral_const_mul, Matrix.mulVec, dotProduct, expectedInfection_apply, s]

theorem expectedInfection_norm_le_exp_of_bound [Nonempty V] {P : Measure Ω}
    {X : ℝ≥0 → Ω → (V → Bool)} {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ c : ℝ}
    (hβ : 0 ≤ β) (hc : 0 ≤ c) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (hfc : ∀ h ∈ activeEdges H, ∀ m ≤ h.card, f m ≤ c * (m : ℝ))
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖expectedInfection P X t‖ ≤ ‖expectedInfection P X 0‖ *
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) :=
  have := hX.isProbabilityMeasure
  norm_le_exp_of_coMembership_bound H hβ hc (continuousOn_expectedInfection H hX)
    (fun s hs ↦ hasDerivWithinAt_expectedInfection H hX hs)
    (fun s _ i ↦ by
      rw [expectedInfection_eq_probReal hX.measurable_eval s i]; exact measureReal_nonneg)
    (fun _ _ i ↦ expectedInfection_deriv_le_linear H hβ hf hfc hX i) ht

/-- **Theorem 4.3 (`\label{thm: vanishing condition for exact mean field model}`, repaired exact
CTMC extinction in mean)**: under the linear spectral threshold `β c_f λ(W) < δ`, the true
expected infection vector `p(t) = E[X(t)]` of the SIS hypergraph CTMC decays exponentially to `0`
as `t → ∞`. -/
theorem thm_vanishing_exact_linear [Nonempty V] {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {K : ℕ} {f : ℕ → ℝ}
    (hβ : 0 ≤ β) (hf : ∀ m, 0 ≤ f m) (hf0 : f 0 = 0)
    (hK : ∀ h ∈ activeEdges H, h.card ≤ K)
    (hspec : β * cfRate K f * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f)) :
    (∀ t ≥ (0 : ℝ), ‖expectedInfection P X t‖ ≤ ‖expectedInfection P X 0‖ *
        Real.exp ((β * cfRate K f * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ∧
      Tendsto (expectedInfection P X) atTop (𝓝 0) ∧
      ∀ i : V, Tendsto (fun t ↦ expectedInfection P X t i) atTop (𝓝 0) := by
  have hfc : ∀ h ∈ activeEdges H, ∀ m ≤ h.card, f m ≤ cfRate K f * (m : ℝ) :=
    fun h hh m hm ↦ le_cfRate_mul hf0 (hm.trans (hK h hh))
  have hbd : ∀ t ≥ (0 : ℝ), ‖expectedInfection P X t‖ ≤ ‖expectedInfection P X 0‖ *
      Real.exp ((β * cfRate K f * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) :=
    fun t ht ↦ expectedInfection_norm_le_exp_of_bound H hβ (cfRate_nonneg K f) hf hfc hX ht
  have hrate : β * cfRate K f * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ < 0 := by
    linarith
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp ((β * cfRate K f *
      (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop hrate tendsto_id)
  have htend_exp : Tendsto (fun t : ℝ ↦ ‖expectedInfection P X 0‖ *
      Real.exp ((β * cfRate K f * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h0
  have htend_norm : Tendsto (fun t : ℝ ↦ ‖expectedInfection P X t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop (0 : ℝ)).mono hbd)
  have htend_vec : Tendsto (expectedInfection P X) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm
  refine ⟨hbd, htend_vec, fun i ↦ ?_⟩
  exact (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp htend_vec

end KolmogorovAndLinearVanishing

end ExactForwardAndLinearVanishing

section ODEComparisonAndUpperSystem

/-- **Theorem 4.1 (`\label{thm: ODI}`, repaired Lipschitz scalar ODE comparison on `[a, b]`)**. -/
theorem thm_odi_on_Icc {a t₀ b K : ℝ} (ht₀ : t₀ ∈ Icc a b) (hK : 0 ≤ K)
    {F : ℝ → ℝ → ℝ} {u y u' y' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ K * |y₁ - y₂|)
    (hu_le : ∀ t ∈ Ioo a b, u' t ≤ F t (u t))
    (hy_eq : ∀ t ∈ Ioo a b, y' t = F t (y t))
    (hinit : u t₀ = y t₀) :
    (∀ t ∈ Icc a t₀, y t ≤ u t) ∧ (∀ t ∈ Icc t₀ b, u t ≤ y t) := by
  refine ⟨?_, ?_⟩
  · exact ODE.ode_comparison_ge_of_backward hK
      (hu_cont.mono (Icc_subset_Icc_right ht₀.2)) (hy_cont.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ hu_deriv t ⟨ht.1, ht.2.trans_le ht₀.2⟩)
      (fun t ht ↦ hy_deriv t ⟨ht.1, ht.2.trans_le ht₀.2⟩)
      (fun t ht ↦ hF_lip t ⟨ht.1, ht.2.trans_le ht₀.2⟩)
      (fun t ht ↦ hu_le t ⟨ht.1, ht.2.trans_le ht₀.2⟩)
      (fun t ht ↦ (hy_eq t ⟨ht.1, ht.2.trans_le ht₀.2⟩).ge) hinit.ge
  · exact ODE.ode_comparison_le_of_le hK
      (hu_cont.mono (Icc_subset_Icc_left ht₀.1)) (hy_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ hu_deriv t ⟨ht₀.1.trans_lt ht.1, ht.2⟩)
      (fun t ht ↦ hy_deriv t ⟨ht₀.1.trans_lt ht.1, ht.2⟩)
      (fun t ht y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using
          hF_lip t ⟨ht₀.1.trans_lt ht.1, ht.2⟩ y₁ y₂)
      (fun t ht ↦ hu_le t ⟨ht₀.1.trans_lt ht.1, ht.2⟩)
      (fun t ht ↦ (hy_eq t ⟨ht₀.1.trans_lt ht.1, ht.2⟩).ge) hinit.le

/-- **Theorem 4.1 (`\label{thm: ODI}`, repaired global Lipschitz scalar ODE comparison on `ℝ`)**.
-/
theorem thm_odi {t₀ K : ℝ} {F : ℝ → ℝ → ℝ} {u y u' y' : ℝ → ℝ}
    (hu_deriv : ∀ t, HasDerivAt u (u' t) t)
    (hy_deriv : ∀ t, HasDerivAt y (y' t) t)
    (hF_lip : ∀ t y₁ y₂, |F t y₁ - F t y₂| ≤ K * |y₁ - y₂|)
    (hu_le : ∀ t, u' t ≤ F t (u t))
    (hy_eq : ∀ t, y' t = F t (y t))
    (hinit : u t₀ = y t₀) :
    (∀ t ≤ t₀, y t ≤ u t) ∧ (∀ t ≥ t₀, u t ≤ y t) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (by simpa using hF_lip t₀ 1 0)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (thm_odi_on_Icc (a := t) (t₀ := t₀) (b := t₀) ⟨ht, le_rfl⟩ hK
      hu_cont.continuousOn hy_cont.continuousOn (fun s _ ↦ hu_deriv s) (fun s _ ↦ hy_deriv s)
      (fun s _ ↦ hF_lip s) (fun s _ ↦ hu_le s) (fun s _ ↦ hy_eq s) hinit).1 t ⟨le_rfl, ht⟩
  · exact (thm_odi_on_Icc (a := t₀) (t₀ := t₀) (b := t) ⟨le_rfl, ht⟩ hK
      hu_cont.continuousOn hy_cont.continuousOn (fun s _ ↦ hu_deriv s) (fun s _ ↦ hy_deriv s)
      (fun s _ ↦ hF_lip s) (fun s _ ↦ hu_le s) (fun s _ ↦ hy_eq s) hinit).2 t ⟨ht, le_rfl⟩

/-- **Theorem 4.2 (`\label{thm: ODI system result}`, repaired forward Kamke--Müller ODE system
comparison on `[0, 1]^V`)**: under `ODE.IsEuclideanQuasimonotoneOn` and Lipschitz regularity on
`ODE.boxCube V 0 1`, `u' ≤ v(·, u)` and `v(·, y) ≤ y'` with `u(t₀) ≤ y(t₀)` yield
`u(t) ≤ y(t)` for all `t ≥ t₀`. -/
theorem thm_odi_system_forward {V : Type*} [Fintype V]
    {v : ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V} {t₀ L : ℝ}
    {u y u' y' : ℝ → EuclideanSpace ℝ V}
    (hu_cont : ContinuousOn u (Ici t₀)) (hy_cont : ContinuousOn y (Ici t₀))
    (hu_mem : ∀ t ≥ t₀, u t ∈ ODE.boxCube V 0 1)
    (hy_mem : ∀ t ≥ t₀, y t ∈ ODE.boxCube V 0 1)
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t)
    (hy_deriv : ∀ t > t₀, HasDerivAt y (y' t) t)
    (hv_lip : ∀ t > t₀, ∀ x ∈ ODE.boxCube V 0 1, ∀ z ∈ ODE.boxCube V 0 1,
      ‖v t x - v t z‖ ≤ L * ‖x - z‖)
    (hv_quasi : ∀ t > t₀, ODE.IsEuclideanQuasimonotoneOn (v t) (ODE.boxCube V 0 1))
    (hu_le : ∀ t > t₀, ∀ i, u' t i ≤ v t (u t) i)
    (hy_ge : ∀ t > t₀, ∀ i, v t (y t) i ≤ y' t i)
    (hinit : ∀ i, u t₀ i ≤ y t₀ i) :
    ∀ t ≥ t₀, ∀ i, u t i ≤ y t i := fun t ht i ↦
  ODE.kamkeComparison_le_of_le (boxCube_sup_closed 0 1)
    (hu_cont.mono Icc_subset_Ici_self) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hu_mem s hs.1.le) (fun s hs ↦ hy_mem s hs.1.le)
    (fun s hs ↦ hu_deriv s hs.1) (fun s hs ↦ hy_deriv s hs.1)
    (fun s hs ↦ hv_lip s hs.1) (fun s hs ↦ hv_quasi s hs.1)
    (fun s hs ↦ hu_le s hs.1) (fun s hs ↦ hy_ge s hs.1) hinit t ⟨ht, le_rfl⟩ i

/-- **Corollary 4.1 (`\label{cor: ODI system result}`, autonomous forward comparison on `[0, 1]^V`
over `[0, ∞)`)**. -/
theorem cor_odi_system_forward {V : Type*} [Fintype V]
    {g : EuclideanSpace ℝ V → EuclideanSpace ℝ V} {L : ℝ} {u y : ℝ → EuclideanSpace ℝ V}
    (hu_cont : ContinuousOn u (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hu_mem : ∀ t ≥ 0, u t ∈ ODE.boxCube V 0 1)
    (hy_mem : ∀ t ≥ 0, y t ∈ ODE.boxCube V 0 1)
    (hu_deriv : ∀ t ≥ 0, ∃ u' : EuclideanSpace ℝ V,
      HasDerivWithinAt u u' (Ici 0) t ∧ ∀ i, u' i ≤ g (u t) i)
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (g (y t)) (Ici 0) t)
    (hg_lip : ∀ x ∈ ODE.boxCube V 0 1, ∀ z ∈ ODE.boxCube V 0 1, ‖g x - g z‖ ≤ L * ‖x - z‖)
    (hg_quasi : ODE.IsEuclideanQuasimonotoneOn g (ODE.boxCube V 0 1))
    (hinit : ∀ i, u 0 i ≤ y 0 i) :
    ∀ t ≥ 0, ∀ i, u t i ≤ y t i :=
  ODE.kamkeComparison_le_on_Ici (boxCube_sup_closed 0 1) hu_cont hy_cont hu_mem hy_mem
    hu_deriv hy_deriv hg_lip hg_quasi hinit

/-- **Global well-posedness, box invariance, exponential decay, and differential-inequality
domination for `P' = upperField (coMembershipMatrix H) β δ c P` on `[0, 1]^V`**. -/
theorem thm_vanishing_upper_boxCube {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hspec : β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    {P₀ : EuclideanSpace ℝ V} (hP₀ : P₀ ∈ ODE.boxCube V 0 1) :
    ∃ P : ℝ → EuclideanSpace ℝ V,
      ContinuousOn P (Ici 0) ∧ P 0 = P₀ ∧
      (∀ t ≥ 0, P t ∈ ODE.boxCube V 0 1) ∧
      (∀ t ≥ 0, HasDerivWithinAt P (upperField (coMembershipMatrix H) β δ c (P t)) (Ici 0) t) ∧
      (∀ Q : ℝ → EuclideanSpace ℝ V, ContinuousOn Q (Ici 0) → Q 0 = P₀ →
        (∀ t ≥ 0, Q t ∈ ODE.boxCube V 0 1) →
        (∀ t ≥ 0, HasDerivWithinAt Q (upperField (coMembershipMatrix H) β δ c (Q t)) (Ici 0) t) →
        EqOn Q P (Ici 0)) ∧
      (∀ t ≥ 0, ‖P t‖ ≤
        ‖P₀‖ * Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ∧
      Tendsto P atTop (𝓝 0) ∧
      (∀ i : V, Tendsto (fun t ↦ P t i) atTop (𝓝 0)) ∧
      (∀ u : ℝ → EuclideanSpace ℝ V, ContinuousOn u (Ici 0) →
        (∀ t ≥ 0, u t ∈ ODE.boxCube V 0 1) →
        (∀ t ≥ 0, ∃ u' : EuclideanSpace ℝ V,
          HasDerivWithinAt u u' (Ici 0) t ∧
          ∀ i, u' i ≤ upperField (coMembershipMatrix H) β δ c (u t) i) →
        (∀ i, u 0 i ≤ P₀ i) →
        (∀ t ≥ 0, ∀ i, 0 ≤ u t i ∧ u t i ≤ P t i) ∧
          Tendsto u atTop (𝓝 0) ∧ ∀ i : V, Tendsto (fun t ↦ u t i) atTop (𝓝 0)) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_upperField (coMembershipMatrix H) β δ c
  obtain ⟨P, hP_cont, hP0, hP_box, hP_deriv, hP_uniq⟩ :=
    ODE.existsUnique_boxCube_globalForward zero_le_one hL
      (fun y hy i hi ↦
        (upperField_inward_boxCube (coMembershipMatrix_nonneg H) hβ hδ.le hc y hy).1 i hi)
      (fun y hy i hi ↦
        (upperField_inward_boxCube (coMembershipMatrix_nonneg H) hβ hδ.le hc y hy).2 i hi)
      hP₀
  have hdecay : ∀ t ≥ 0, ‖P t‖ ≤
      ‖P₀‖ * Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) := by
    intro t ht
    refine hP0 ▸ norm_le_exp_of_coMembership_bound H hβ hc hP_cont hP_deriv
      (fun s hs i ↦ (hP_box s hs i).1) (fun s hs i ↦ ?_) ht
    rw [upperField_apply]
    have hW_nn : 0 ≤ (coMembershipMatrix H *ᵥ (P s).ofLp) i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (coMembershipMatrix_nonneg H i j) (hP_box s hs j).1
    have hbc_nn : 0 ≤ β * c * (coMembershipMatrix H *ᵥ (P s).ofLp) i :=
      mul_nonneg (mul_nonneg hβ hc) hW_nn
    linarith [mul_le_of_le_one_right hbc_nn (sub_le_self _ (hP_box s hs i).1)]
  have hrate : β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ < 0 := by linarith
  have h0 : Tendsto (fun t : ℝ ↦
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop hrate tendsto_id)
  have htend_exp : Tendsto (fun t : ℝ ↦ ‖P₀‖ *
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h0
  have htend_P : Tendsto P atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono hdecay))
  have htend_Pi : ∀ i : V, Tendsto (fun t ↦ P t i) atTop (𝓝 0) := fun i ↦
    (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp htend_P
  refine ⟨P, hP_cont, hP0, hP_box, hP_deriv, hP_uniq, hdecay, htend_P, htend_Pi, ?_⟩
  intro u hu_cont hu_box hu_deriv hu0
  have hcomp : ∀ t ≥ 0, ∀ i, u t i ≤ P t i :=
    cor_odi_system_forward hu_cont hP_cont hu_box hP_box hu_deriv hP_deriv
      (fun x hx z hz ↦ hL.norm_sub_le hx hz)
      (upperField_isQuasimonotoneOn_boxCube (coMembershipMatrix_nonneg H) hβ hc)
      (fun i ↦ by rw [hP0]; exact hu0 i)
  have hbounds : ∀ t ≥ 0, ∀ i, 0 ≤ u t i ∧ u t i ≤ P t i :=
    fun t ht i ↦ ⟨(hu_box t ht i).1, hcomp t ht i⟩
  have htend_ui : ∀ i : V, Tendsto (fun t ↦ u t i) atTop (𝓝 0) := fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htend_Pi i)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hbounds t ht i).1)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hbounds t ht i).2)
  have htend_u : Tendsto u atTop (𝓝 0) := by
    have hnorm_le : ∀ t ≥ 0, ‖u t‖ ≤ ‖P t‖ := fun t ht ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦
        sq_le_sq' (by linarith [(hbounds t ht i).1, (hbounds t ht i).2]) (hbounds t ht i).2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_zero_iff_norm_tendsto_zero.mp htend_P)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono hnorm_le))
  exact ⟨hbounds, htend_u, htend_ui⟩

end ODEComparisonAndUpperSystem

section ConcaveSurvivalAndExtinctionTime

theorem cfRate_le_of_concaveOn (K : ℕ) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (hf1 : 0 ≤ f 1) : cfRate K (fun m ↦ f m) ≤ f 1 := by
  refine max_le (Finset.sup'_le _ _ fun m hm ↦ ?_) hf1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
  exact (div_le_iff₀ hm_pos).mpr
    (by simpa [mul_comm] using concaveOn_apply_nat_le_one_mul hf hf0 m)

theorem setOf_exists_infected_eq_sum_pos {V Ω : Type*} [Fintype V]
    (X : ℝ≥0 → Ω → (V → Bool)) (t : ℝ≥0) :
    {ω | ∃ i : V, X t ω i = true} = {ω | 0 < ∑ i : V, coordInd i (X t ω)} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    have h1 : (1 : ℝ) ≤ ∑ j : V, coordInd j (X t ω) :=
      (coordInd_true hi).symm.trans_le
        (Finset.single_le_sum (fun j _ ↦ coordInd_nonneg j _) (Finset.mem_univ i))
    linarith
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ i : V, coordInd i (X t ω) = 0 := Finset.sum_eq_zero fun i _ ↦
      coordInd_false (Bool.eq_false_iff.mpr (hnone i))
    linarith

private lemma sum_le_sqrt_card_mul_norm {V : Type*} [Fintype V] (v : V → ℝ) :
    ∑ i : V, v i ≤ Real.sqrt (Fintype.card V) * ‖WithLp.toLp 2 v‖ := by
  have hcs := real_inner_le_norm (WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)) (WithLp.toLp 2 v)
  have h1 : ‖(WithLp.toLp 2 fun _ : V ↦ (1 : ℝ) : EuclideanSpace ℝ V)‖ =
      Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; simp
  have hinner : ⟪(WithLp.toLp 2 fun _ : V ↦ (1 : ℝ) : EuclideanSpace ℝ V), WithLp.toLp 2 v⟫ =
      ∑ i : V, v i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]; simp
  simpa only [hinner, h1] using hcs

private lemma probReal_exists_infected_le_sqrt_mul_norm {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → (V → Bool)}
    (hX : ∀ s : ℝ≥0, Measurable (X s)) (t : ℝ≥0) :
    P.real {ω | ∃ i : V, X t ω i = true} ≤
      Real.sqrt (Fintype.card V) * ‖expectedInfection P X (t : ℝ)‖ := by
  have hmeas : MeasurableSet {ω | ∃ i : V, X t ω i = true} :=
    (hX t) (Set.toFinite {x : V → Bool | ∃ i : V, x i = true}).measurableSet
  have hpt : ∀ ω : Ω,
      Set.indicator {ω | ∃ i : V, X t ω i = true} (fun _ ↦ (1 : ℝ)) ω ≤
        ∑ i : V, coordInd i (X t ω) := fun ω ↦ by
    by_cases hω : ∃ i : V, X t ω i = true
    · obtain ⟨i, hi⟩ := hω
      rw [Set.indicator_of_mem (⟨i, hi⟩ : ω ∈ {ω | ∃ i : V, X t ω i = true})]
      exact (coordInd_true hi).symm.trans_le
        (Finset.single_le_sum (fun j _ ↦ coordInd_nonneg j _) (Finset.mem_univ i))
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun i _ ↦ coordInd_nonneg i _
  have hint1 : Integrable (Set.indicator {ω | ∃ i : V, X t ω i = true} (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have hint2 : Integrable (fun ω ↦ ∑ i : V, coordInd i (X t ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_coordInd hX t i
  have hmono := integral_mono hint1 hint2 hpt
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_coordInd hX t i] at hmono
  have hsum_eq : ∑ i : V, ∫ ω, coordInd i (X t ω) ∂P =
      ∑ i : V, expectedInfection P X (t : ℝ) i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [expectedInfection_apply]
  change P.real {ω | ∃ i : V, X t ω i = true} ≤ _ at hmono
  rw [hsum_eq] at hmono
  have hcs := sum_le_sqrt_card_mul_norm (expectedInfection P X (t : ℝ)).ofLp
  exact hmono.trans hcs

/-- **Theorem 6.1 (Concave CTMC exponential survival bound)**: when `f` is concave on `[0, ∞)`
with `f(0) = 0`, `f(m) ≥ 0`, and `P(X_i(0) = 1) ≤ i₀`, the survival probability satisfies
`P(∑_{i ∈ V} X_i(t) > 0) ≤ |V| · i₀ · exp((β f(1) λ(W) - δ) t)`. -/
theorem thm_exact_concave_decay {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]
    {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)} {ν : Measure (V → Bool)}
    (H : Hypergraph V) {β δ : ℝ} {f : ℝ → ℝ} (hβ : 0 ≤ β)
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν
      (sisGeneratorMatrix H β δ (fun m ↦ f m)))
    {i₀ : ℝ} (hi₀ : ∀ i : V, P.real {ω | X 0 ω i = true} ≤ i₀) :
    (∀ t : ℝ≥0, P.real {ω | ∃ i : V, X t ω i = true} ≤
        (Fintype.card V : ℝ) * i₀ *
          Real.exp ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ))) ∧
      (β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ →
        Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ∃ i : V, X t ω i = true}) atTop (𝓝 0)) := by
  have := hX.isProbabilityMeasure
  have hf1_nn : 0 ≤ f 1 := by simpa using hf_nonneg 1
  have hfc : ∀ h ∈ activeEdges H, ∀ m ≤ h.card, f m ≤ f 1 * (m : ℝ) := fun _ _ m _ ↦
    concaveOn_apply_nat_le_one_mul hf_conc hf0 m
  have hi₀_nn : 0 ≤ i₀ := by
    obtain ⟨i⟩ := ‹Nonempty V›; exact le_trans measureReal_nonneg (hi₀ i)
  have hp0_norm : ‖expectedInfection P X 0‖ ≤ Real.sqrt (Fintype.card V) * i₀ := by
    have hsq : ‖expectedInfection P X 0‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * i₀) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : V, (expectedInfection P X 0 i) ^ 2
          ≤ ∑ _i : V, i₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h0 : 0 ≤ expectedInfection P X 0 i := by
              rw [expectedInfection_eq_probReal hX.measurable_eval 0 i]; exact measureReal_nonneg
            have hle : expectedInfection P X 0 i ≤ i₀ := by
              rw [expectedInfection_eq_probReal hX.measurable_eval 0 i]; simpa using hi₀ i
            exact sq_le_sq' (by linarith) hle
        _ = (Fintype.card V : ℝ) * i₀ ^ 2 := by simp
        _ = (Real.sqrt (Fintype.card V) * i₀) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hi₀_nn)]
      at hsqrt
  have hbound : ∀ t : ℝ≥0, P.real {ω | ∃ i : V, X t ω i = true} ≤
      (Fintype.card V : ℝ) * i₀ *
        Real.exp
          ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ)) := by
    intro t
    have h1 := probReal_exists_infected_le_sqrt_mul_norm P hX.measurable_eval t
    have h2 := expectedInfection_norm_le_exp_of_bound H hβ hf1_nn hf_nonneg hfc hX t.coe_nonneg
    have h3 : ‖expectedInfection P X (t : ℝ)‖ ≤ Real.sqrt (Fintype.card V) * i₀ *
        Real.exp ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_right hp0_norm (Real.exp_pos _).le)
    calc P.real {ω | ∃ i : V, X t ω i = true}
        ≤ Real.sqrt (Fintype.card V) * ‖expectedInfection P X (t : ℝ)‖ := h1
      _ ≤ Real.sqrt (Fintype.card V) * (Real.sqrt (Fintype.card V) * i₀ *
            Real.exp
              ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = (Fintype.card V : ℝ) * i₀ *
            Real.exp
              ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ)) := by
          have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card V))
          rw [← mul_assoc, ← mul_assoc, hsq]
  refine ⟨hbound, fun hspec ↦ ?_⟩
  have hrate : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ < 0 := by linarith
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNNReal, fun _ h ↦ Real.toNNReal_le_iff_le_coe.mp h⟩
  have h0 : Tendsto (fun t : ℝ≥0 ↦
      Real.exp ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds.neg_mul_atTop hrate tendsto_id).comp hcoe)
  have htend_exp : Tendsto (fun t : ℝ≥0 ↦ (Fintype.card V : ℝ) * i₀ *
      Real.exp ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (t : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall hbound)

/-- Pathwise extinction time `τ(ω) = inf {t ≥ 0 | ∀ i, X_i(t, ω) = false}`. -/
@[expose] def extinctionTime {Ω V : Type*} (X : ℝ≥0 → Ω → (V → Bool)) (ω : Ω) : ℝ :=
  sInf {t : ℝ | ∃ ht : 0 ≤ t, ∀ i : V, X ⟨t, ht⟩ ω i = false}

theorem extinctionTime_def {Ω V : Type*} (X : ℝ≥0 → Ω → (V → Bool)) (ω : Ω) :
    extinctionTime X ω = sInf {t : ℝ | ∃ ht : 0 ≤ t, ∀ i : V, X ⟨t, ht⟩ ω i = false} := rfl

theorem extinctionTime_nonneg {Ω V : Type*} (X : ℝ≥0 → Ω → (V → Bool)) (ω : Ω) :
    0 ≤ extinctionTime X ω := Real.sInf_nonneg fun _ ⟨ht, _⟩ ↦ ht

section ExtinctionTimeProofs

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
  [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)]

omit [MeasurableSpace (V → Bool)] [MeasurableSingletonClass (V → Bool)] in
private lemma exp_smul_sisGeneratorMatrix_zero_state (H : Hypergraph V) (β δ : ℝ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (r : ℝ) :
    NormedSpace.exp (r • sisGeneratorMatrix H β δ f) (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  let x₀ : V → Bool := fun _ ↦ false
  let Q := sisGeneratorMatrix H β δ f
  let g : ℝ → ℝ := fun u ↦ NormedSpace.exp (u • Q) x₀ x₀
  have hderiv : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have hd := Matrix.hasDerivAt_exp_smul_const_apply Q u x₀ x₀
    rw [Matrix.exp_smul_mul_self Q u] at hd
    have hmul0 : (Q * NormedSpace.exp (u • Q)) x₀ x₀ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      dsimp only [Q, x₀]
      rw [sisGeneratorMatrix_zero_state_row H β δ hf0 z, zero_mul]
    rwa [hmul0] at hd
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) r 0
  simpa [g, zero_smul, NormedSpace.exp_zero] using hconst

private lemma eq_const_on_Icc_shift_of_forall_dyadic {S : Type*} {x : ℝ≥0 → S}
    (hx : ProbabilityTheory.IsRightConstantPath x) {s₀ s₁ : ℝ≥0} (hs : s₀ < s₁) {a : S}
    (hdyad : ∀ (n : ℕ) (k : Fin (2 ^ n + 1)),
      x (s₀ + ((k : ℕ) : ℝ≥0) * ((s₁ - s₀) / (2 ^ n : ℝ≥0))) = a) :
    ∀ u ∈ Set.Icc s₀ s₁, x u = a := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with hu1 | hus
  · subst hu1; simpa [add_tsub_cancel_of_le hu.1] using hdyad 0 ⟨1, by decide⟩
  · obtain ⟨δ, hδ, hconst⟩ := hx u
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have htend : Tendsto (fun n : ℕ ↦ (s₁ - s₀) / (2 ^ n : ℝ≥0)) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul hpow
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
    set h : ℝ≥0 := (s₁ - s₀) / (2 ^ n : ℝ≥0)
    have hhpos : 0 < h := div_pos (tsub_pos_of_lt hs) (by positivity)
    have hlt : (u - s₀) / h < ((2 ^ n : ℕ) : ℝ≥0) := by
      rw [div_lt_iff₀ hhpos, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
      exact tsub_lt_tsub_right_of_le hu.1 hus
    have hm_lt : ⌊(u - s₀) / h⌋₊ < 2 ^ n := (Nat.floor_lt zero_le).mpr hlt
    have hpt : s₀ + ((⌊(u - s₀) / h⌋₊ + 1 : ℕ) : ℝ≥0) * h ∈ Set.Ico u (u + δ) := by
      refine ⟨?_, ?_⟩
      · have h1 : u - s₀ ≤ ((⌊(u - s₀) / h⌋₊ + 1 : ℕ) : ℝ≥0) * h :=
          (div_le_iff₀ hhpos).mp (by exact_mod_cast (Nat.lt_floor_add_one ((u - s₀) / h)).le)
        calc u = s₀ + (u - s₀) := (add_tsub_cancel_of_le hu.1).symm
          _ ≤ s₀ + ((⌊(u - s₀) / h⌋₊ + 1 : ℕ) : ℝ≥0) * h := add_le_add_right h1 s₀
      · have h1 : (⌊(u - s₀) / h⌋₊ : ℝ≥0) * h ≤ u - s₀ :=
          (le_div_iff₀ hhpos).mp (Nat.floor_le zero_le)
        push_cast; rw [add_mul, one_mul, ← add_assoc]
        have h2 : s₀ + (⌊(u - s₀) / h⌋₊ : ℝ≥0) * h ≤ u :=
          (add_le_add_right h1 s₀).trans_eq (add_tsub_cancel_of_le hu.1)
        calc (s₀ + (⌊(u - s₀) / h⌋₊ : ℝ≥0) * h) + h
            ≤ u + h := by gcongr
          _ < u + δ := by gcongr
    exact (hconst _ hpt).symm.trans (hdyad n ⟨⌊(u - s₀) / h⌋₊ + 1, Nat.add_lt_add_right hm_lt 1⟩)

private lemma ae_stay_zero_state_on_Icc {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f))
    {s₀ s₁ : ℝ≥0} (hs : s₀ ≤ s₁) :
    ∀ᵐ ω ∂P, X s₀ ω = (fun _ ↦ false) → ∀ u ∈ Set.Icc s₀ s₁, X u ω = (fun _ ↦ false) := by
  have := hX.isProbabilityMeasure
  let x₀ : V → Bool := fun _ ↦ false
  rcases eq_or_lt_of_le hs with rfl | hslt
  · exact Eventually.of_forall fun ω hω u hu ↦ (le_antisymm hu.2 hu.1) ▸ hω
  · let tGrid (n : ℕ) (k : Fin (2 ^ n + 1)) : ℝ≥0 :=
      s₀ + ((k : ℕ) : ℝ≥0) * ((s₁ - s₀) / (2 ^ n : ℝ≥0))
    let B (n : ℕ) : Set Ω := {ω | ∀ k : Fin (2 ^ n + 1), X (tGrid n k) ω = x₀}
    have hB_meas (n : ℕ) : MeasurableSet (B n) := by
      have heq : B n = ⋂ k : Fin (2 ^ n + 1), X (tGrid n k) ⁻¹' {x₀} := by ext; simp [B]
      rw [heq]
      exact MeasurableSet.iInter fun k ↦
        (hX.measurable_eval (tGrid n k)) (measurableSet_singleton x₀)
    have hB_anti : Antitone B := fun m n hmn ω hω k ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hk_lt : 2 ^ d * (k : ℕ) < 2 ^ (m + d) + 1 := by
        have hk := Nat.lt_succ_iff.mp k.isLt; rw [pow_add, mul_comm (2 ^ m)]
        nlinarith [Nat.one_le_pow d 2 (by decide)]
      have hgrid : tGrid (m + d) ⟨2 ^ d * (k : ℕ), hk_lt⟩ = tGrid m k := by
        dsimp only [tGrid]; congr 1; push_cast
        rw [pow_add, mul_comm ((2 : ℝ≥0) ^ m) ((2 : ℝ≥0) ^ d)]
        have : (2 : ℝ≥0) ^ d ≠ 0 := by positivity
        have : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
        field_simp
      exact hgrid ▸ hω ⟨2 ^ d * (k : ℕ), hk_lt⟩
    have hPB (n : ℕ) : P (B n) = P {ω | X s₀ ω = x₀} := by
      have hmono : Monotone (tGrid n) := fun a b hab ↦
        add_le_add_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Fin.val_le_of_le hab)) zero_le) s₀
      have hcyl := hX.prob_cylinder_eq (2 ^ n) (tGrid n) hmono (fun _ ↦ x₀)
      change P (B n) = _
      rw [hcyl, ProbabilityTheory.ctmcCylinderMass_def]
      have hhead : (∑ i₀ : V → Bool, ν {i₀} *
          ENNReal.ofReal (NormedSpace.exp ((tGrid n 0 : ℝ) • sisGeneratorMatrix H β δ f) i₀ x₀)) =
          P {ω | X s₀ ω = x₀} := by
        have ht0 : tGrid n 0 = s₀ := by simp [tGrid]
        rw [ht0, hX.prob_eval_eq s₀ x₀]
      have htail : ∏ k : Fin (2 ^ n), ENNReal.ofReal
          (NormedSpace.exp (((tGrid n k.succ : ℝ) - tGrid n k.castSucc) •
            sisGeneratorMatrix H β δ f) x₀ x₀) = 1 := Finset.prod_eq_one fun k _ ↦ by
        rw [exp_smul_sisGeneratorMatrix_zero_state H β δ hf0 _, ENNReal.ofReal_one]
      rw [hhead, htail, mul_one]
    have hlim_P := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top P (B 0)⟩
    have hP_inter : P (⋂ n, B n) = P {ω | X s₀ ω = x₀} :=
      tendsto_nhds_unique hlim_P
        ((tendsto_const_nhds (x := P {ω | X s₀ ω = x₀})).congr fun n ↦ (hPB n).symm)
    have hsub : (⋂ n, B n) ⊆ {ω | X s₀ ω = x₀} := fun ω hω ↦ by
      have ht0 : tGrid 0 ⟨0, Nat.zero_lt_succ _⟩ = s₀ := by simp [tGrid]
      have h0 := (Set.mem_iInter.mp hω 0) ⟨0, Nat.zero_lt_succ _⟩
      rwa [ht0] at h0
    have hdiff0 : P ({ω | X s₀ ω = x₀} \ ⋂ n, B n) = 0 := by
      rw [measure_sdiff hsub (MeasurableSet.iInter hB_meas).nullMeasurableSet
          (measure_ne_top P _), hP_inter, tsub_self]
    have hae_mem : ∀ᵐ ω ∂P, X s₀ ω = x₀ → ω ∈ ⋂ n, B n := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdiff0] with ω hω hs₀
      by_contra hnot; exact hω ⟨hs₀, hnot⟩
    filter_upwards [hae_mem, hX.ae_isRightConstantPath] with ω hmem hrc hs₀ u hu
    exact eq_const_on_Icc_shift_of_forall_dyadic hrc hslt
      (fun n k ↦ Set.mem_iInter.mp (hmem hs₀) n k) u hu

theorem ae_absorbed_zero_state {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν (sisGeneratorMatrix H β δ f)) :
    ∀ᵐ ω ∂P, ∀ t₀ t : ℝ≥0, t₀ ≤ t →
      X t₀ ω = (fun _ ↦ false) → X t ω = (fun _ ↦ false) := by
  have hrat : ∀ᵐ ω ∂P, ∀ (q : ℚ) (N : ℕ), 0 ≤ q → (q : ℝ) ≤ N →
      X (Real.toNNReal (q : ℝ)) ω = (fun _ ↦ false) →
      ∀ u ∈ Set.Icc (Real.toNNReal (q : ℝ)) (N : ℝ≥0), X u ω = (fun _ ↦ false) := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro N
    by_cases hqN : 0 ≤ q ∧ (q : ℝ) ≤ N
    · have hle : Real.toNNReal (q : ℝ) ≤ (N : ℝ≥0) := by
        exact_mod_cast
          (by simpa [Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hqN.1)] using hqN.2)
      filter_upwards [ae_stay_zero_state_on_Icc H hf0 hX hle] with ω hω _ _
      exact hω
    · exact Eventually.of_forall fun _ h1 h2 ↦ (hqN ⟨h1, h2⟩).elim
  filter_upwards [hX.ae_isRightConstantPath, hrat] with ω hrc hgrid t₀ t ht₀t hx₀
  obtain ⟨δ', hδ', hconst⟩ := hrc t₀
  rcases lt_or_ge t (t₀ + δ') with hlt | hge
  · exact hconst t ⟨ht₀t, hlt⟩ |>.trans hx₀
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (t₀ : ℝ) (by exact_mod_cast hδ'))
    have hq_nn : 0 ≤ q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt t₀.coe_nonneg hq1
      exact_mod_cast this.le
    let qNN : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hq_coe : (qNN : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq_nn)
    have hq_mem : qNN ∈ Set.Ico t₀ (t₀ + δ') :=
      ⟨by exact_mod_cast hq1.le.trans_eq hq_coe.symm, by exact_mod_cast (hq_coe.trans_lt hq2)⟩
    have hxq : X qNN ω = (fun _ ↦ false) := (hconst qNN hq_mem).trans hx₀
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    have hqt : (q : ℝ) ≤ (t : ℝ) :=
      (hq2.trans_le (by exact_mod_cast hge : (t₀ : ℝ) + (δ' : ℝ) ≤ (t : ℝ))).le
    exact hgrid q N hq_nn (hqt.trans hN) hxq t
      ⟨by exact_mod_cast hq_coe.symm ▸ hqt, by exact_mod_cast hN⟩

theorem ae_eventually_extinct [Nonempty V] {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℝ → ℝ}
    (hβ : 0 ≤ β) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν
      (sisGeneratorMatrix H β δ (fun m ↦ f m))) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, X t ω = (fun _ ↦ false) := by
  have := hX.isProbabilityMeasure
  let x₀ : V → Bool := fun _ ↦ false
  let A : Set Ω := {ω | ∃ n : ℕ, X (n : ℝ≥0) ω = x₀}
  have hdecay := thm_exact_concave_decay H hβ hf_conc hf0 hf_nonneg hX
    (fun _ ↦ measureReal_le_one)
  have hP_le : ∀ n : ℕ, P.real Aᶜ ≤ P.real {ω | ∃ i : V, X (n : ℝ≥0) ω i = true} := fun n ↦ by
    refine measureReal_mono fun ω hω ↦ ?_
    change ∃ i : V, X (n : ℝ≥0) ω i = true
    by_contra hnone
    push Not at hnone
    exact hω ⟨n, funext fun i ↦ Bool.eq_false_iff.mpr (hnone i)⟩
  have htend0 : Tendsto (fun n : ℕ ↦ P.real {ω | ∃ i : V, X (n : ℝ≥0) ω i = true}) atTop (𝓝 0) :=
    (hdecay.2 hspec).comp tendsto_natCast_atTop_atTop
  have hPAc_zero : P Aᶜ = 0 := by
    have hreal : P.real Aᶜ = 0 :=
      le_antisymm (ge_of_tendsto htend0 (Eventually.of_forall hP_le)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top P Aᶜ)).mp hreal
  have hae_A : ∀ᵐ ω ∂P, ω ∈ A := by
    rw [ae_iff, ← Set.compl_def]
    exact hPAc_zero
  filter_upwards [hae_A] with ω ⟨n, hn⟩
  exact ⟨n, hn⟩

theorem ae_lt_extinctionTime_iff [Nonempty V] {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℝ → ℝ}
    (hβ : 0 ≤ β) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν
      (sisGeneratorMatrix H β δ (fun m ↦ f m))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) < extinctionTime X ω ↔ ∃ i : V, X t ω i = true := by
  have hf0' : (fun m : ℕ ↦ f m) 0 = 0 := by simpa using hf0
  filter_upwards [hX.ae_isRightConstantPath, ae_absorbed_zero_state H hf0' hX,
    ae_eventually_extinct H hβ hf_conc hf0 hf_nonneg hspec hX] with
    ω hrc habs hext t
  let Sω : Set ℝ := {s : ℝ | ∃ hs : 0 ≤ s, ∀ i : V, X ⟨s, hs⟩ ω i = false}
  have hS_bdd : BddBelow Sω := ⟨0, fun _ ⟨hs, _⟩ ↦ hs⟩
  constructor
  · intro hlt; by_contra hnone; push Not at hnone
    exact hlt.not_ge (csInf_le hS_bdd ⟨t.coe_nonneg, fun i ↦ Bool.eq_false_iff.mpr (hnone i)⟩)
  · rintro ⟨i, hi⟩
    obtain ⟨t₁, ht₁⟩ := hext
    have hne : Sω.Nonempty := ⟨(t₁ : ℝ), t₁.coe_nonneg, fun j ↦ congrFun ht₁ j⟩
    obtain ⟨δ', hδ', hconst⟩ := hrc t
    have hlb : ∀ s ∈ Sω, (t : ℝ) + (δ' : ℝ) ≤ s := fun s ⟨hs, hs_false⟩ ↦ by
      by_contra hlt; push Not at hlt
      rcases le_or_gt s (t : ℝ) with hle | hgt
      · have hfalse : X t ω i = false := congrFun (habs ⟨s, hs⟩ t hle (funext hs_false)) i
        rw [hi] at hfalse; cases hfalse
      · have htrue : X ⟨s, hs⟩ ω i = true :=
          (congrFun (hconst ⟨s, hs⟩ ⟨hgt.le, hlt⟩) i).trans hi
        rw [hs_false i] at htrue; cases htrue
    have hle_inf : (t : ℝ) + (δ' : ℝ) ≤ extinctionTime X ω := le_csInf hne hlb
    have hδ_pos : (0 : ℝ) < (δ' : ℝ) := hδ'
    linarith

theorem probReal_gt_extinctionTime_eq [Nonempty V] {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℝ → ℝ}
    (hβ : 0 ≤ β) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν
      (sisGeneratorMatrix H β δ (fun m ↦ f m)))
    (t : ℝ≥0) :
    P.real {ω | (t : ℝ) < extinctionTime X ω} = P.real {ω | ∃ i : V, X t ω i = true} :=
  measureReal_congr <|
    (ae_lt_extinctionTime_iff H hβ hf_conc hf0 hf_nonneg hspec hX).mono fun _ hω ↦
      hω t

private def ratExtinctionTime {Ω V : Type*} (X : ℝ≥0 → Ω → (V → Bool)) (ω : Ω) : ℝ :=
  sInf {s : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = s ∧ X (Real.toNNReal (q : ℝ)) ω = fun _ ↦ false}

omit [Fintype V] [DecidableEq V] in
private lemma measurable_ratExtinctionTime {X : ℝ≥0 → Ω → (V → Bool)}
    (hX : ∀ t : ℝ≥0, Measurable (X t)) :
    Measurable (ratExtinctionTime X) := by
  let x₀ : V → Bool := fun _ ↦ false
  have hnonneg : ∀ ω, 0 ≤ ratExtinctionTime X ω := fun ω ↦
    Real.sInf_nonneg fun _ ⟨q, hq, hqs, _⟩ ↦ hqs ▸ by exact_mod_cast hq
  refine measurable_of_Iic fun t ↦ ?_
  rcases lt_or_ge t 0 with ht | ht
  · have : ratExtinctionTime X ⁻¹' Iic t = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le (hnonneg ω)
    rw [this]; exact MeasurableSet.empty
  · have hpre : ratExtinctionTime X ⁻¹' Iic t =
        (⋂ q : ℚ, if 0 ≤ q then {ω | X (Real.toNNReal (q : ℝ)) ω ≠ x₀} else Set.univ) ∪
          ⋂ n : ℕ, ⋃ q : ℚ,
            if 0 ≤ q ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) then
              {ω | X (Real.toNNReal (q : ℝ)) ω = x₀} else ∅ := by
      ext ω
      simp only [ratExtinctionTime, Set.mem_preimage, Set.mem_Iic, Set.mem_union,
        Set.mem_iInter, Set.mem_iUnion]
      let SQ : Set ℝ :=
        {s : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = s ∧ X (Real.toNNReal (q : ℝ)) ω = x₀}
      have hSQ_bdd : BddBelow SQ :=
        ⟨0, by rintro _ ⟨q, hq, rfl, _⟩; exact Rat.cast_nonneg.mpr hq⟩
      change sInf SQ ≤ t ↔ _
      constructor
      · intro hle
        by_cases hne : SQ.Nonempty
        · right; intro n
          have hlt : sInf SQ < t + 1 / ((n : ℝ) + 1) :=
            hle.trans_lt (lt_add_of_pos_right t (by positivity))
          obtain ⟨s, ⟨q, hq, rfl, hxq⟩, hs⟩ := (csInf_lt_iff hSQ_bdd hne).mp hlt
          exact ⟨q, by rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hq, hs⟩).elim]; exact hxq⟩
        · left; intro q; split_ifs with hq
          · exact fun hxq ↦ hne ⟨(q : ℝ), q, hq, rfl, hxq⟩
          · trivial
      · rintro (hempty | hseq)
        · have hSQ_empty : SQ = ∅ := by
            ext s; simp only [SQ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_exists, not_and]
            intro q hq _ hxq
            have hmem := hempty q
            rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hq).elim] at hmem
            exact hmem hxq
          change sInf SQ ≤ t; rw [hSQ_empty, Real.sInf_empty]; exact ht
        · have hle_eps : ∀ n : ℕ, sInf SQ ≤ t + 1 / ((n : ℝ) + 1) := fun n ↦ by
            obtain ⟨q, hq⟩ := hseq n
            by_cases hcond : 0 ≤ q ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1)
            · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim] at hq
              exact (csInf_le hSQ_bdd ⟨q, hcond.1, rfl, hq⟩).trans hcond.2.le
            · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim] at hq; exact hq.elim
          have htend : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
            simpa only [add_zero] using
              tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          exact ge_of_tendsto htend (Eventually.of_forall hle_eps)
    rw [hpre]
    refine MeasurableSet.union (MeasurableSet.iInter fun q ↦ ?_)
      (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_)
    · split_ifs
      · exact ((hX _) (measurableSet_singleton x₀)).compl
      · exact MeasurableSet.univ
    · split_ifs
      · exact (hX _) (measurableSet_singleton x₀)
      · exact MeasurableSet.empty

theorem aestronglyMeasurable_extinctionTime [Nonempty V] {P : Measure Ω}
    {X : ℝ≥0 → Ω → (V → Bool)} {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ}
    {f : ℝ → ℝ} (hβ : 0 ≤ β) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν
      (sisGeneratorMatrix H β δ (fun m ↦ f m))) :
    AEStronglyMeasurable (extinctionTime X) P := by
  let x₀ : V → Bool := fun _ ↦ false
  have hae : extinctionTime X =ᵐ[P] ratExtinctionTime X := by
    filter_upwards [hX.ae_isRightConstantPath,
      ae_eventually_extinct H hβ hf_conc hf0 hf_nonneg hspec hX] with ω hrc hext
    let Sω : Set ℝ := {s : ℝ | ∃ hs : 0 ≤ s, ∀ i : V, X ⟨s, hs⟩ ω i = false}
    let SQ : Set ℝ :=
      {s : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = s ∧ X (Real.toNNReal (q : ℝ)) ω = x₀}
    obtain ⟨t₁, ht₁⟩ := hext
    obtain ⟨δ₁, hδ₁, hconst₁⟩ := hrc t₁
    obtain ⟨q₁, hq₁a, hq₁b⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (t₁ : ℝ) (by exact_mod_cast hδ₁))
    have hq₁_nn : 0 ≤ q₁ := by
      have : (0 : ℝ) < (q₁ : ℝ) := lt_of_le_of_lt t₁.coe_nonneg hq₁a; exact_mod_cast this.le
    have hq₁_coe : (Real.toNNReal (q₁ : ℝ) : ℝ) = (q₁ : ℝ) :=
      Real.coe_toNNReal (q₁ : ℝ) (by exact_mod_cast hq₁_nn)
    have hq₁_mem : Real.toNNReal (q₁ : ℝ) ∈ Set.Ico t₁ (t₁ + δ₁) :=
      ⟨by exact_mod_cast hq₁a.le.trans_eq hq₁_coe.symm, by exact_mod_cast hq₁_coe.trans_lt hq₁b⟩
    have hSQ_ne : SQ.Nonempty := ⟨(q₁ : ℝ), q₁, hq₁_nn, rfl, (hconst₁ _ hq₁_mem).trans ht₁⟩
    have hS_bdd : BddBelow Sω := ⟨0, fun _ ⟨hs, _⟩ ↦ hs⟩
    have hSQ_bdd : BddBelow SQ :=
      ⟨0, by rintro _ ⟨q, hq, rfl, _⟩; exact Rat.cast_nonneg.mpr hq⟩
    have hle1 : extinctionTime X ω ≤ ratExtinctionTime X ω := by
      refine csInf_le_csInf hS_bdd hSQ_ne fun s ⟨q, hq, hqs, hxq⟩ ↦ ?_
      have hs_nn : 0 ≤ s := hqs ▸ Rat.cast_nonneg.mpr hq
      have hnn : (⟨s, hs_nn⟩ : ℝ≥0) = Real.toNNReal (q : ℝ) := by
        apply NNReal.coe_injective
        change s = (Real.toNNReal (q : ℝ) : ℝ)
        rw [Real.coe_toNNReal (q : ℝ) (Rat.cast_nonneg.mpr hq), hqs]
      exact ⟨hs_nn, fun i ↦ congrFun (hnn ▸ hxq) i⟩
    have hle2 : ratExtinctionTime X ω ≤ extinctionTime X ω := by
      have hS_ne : Sω.Nonempty := ⟨(t₁ : ℝ), t₁.coe_nonneg, fun i ↦ congrFun ht₁ i⟩
      refine le_csInf hS_ne fun s ⟨hs, hs_false⟩ ↦ ?_
      let sNN : ℝ≥0 := ⟨s, hs⟩
      obtain ⟨δ', hδ', hconst⟩ := hrc sNN
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (lt_add_of_pos_right s (lt_min hδ' hε))
      have hq_nn : 0 ≤ q := by
        have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hs hqa; exact_mod_cast this.le
      have hq_coe : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) :=
        Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq_nn)
      have hq_lt : (Real.toNNReal (q : ℝ) : ℝ) < ((sNN + δ' : ℝ≥0) : ℝ) := by
        rw [hq_coe, NNReal.coe_add]
        exact hqb.trans_le <| by
          change s + min (δ' : ℝ) ε ≤ s + (δ' : ℝ)
          gcongr
          exact min_le_left _ _
      have hq_mem : Real.toNNReal (q : ℝ) ∈ Set.Ico sNN (sNN + δ') :=
        ⟨by exact_mod_cast hqa.le.trans_eq hq_coe.symm, NNReal.coe_lt_coe.mp hq_lt⟩
      have hxq : X (Real.toNNReal (q : ℝ)) ω = x₀ := (hconst _ hq_mem).trans (funext hs_false)
      exact (csInf_le hSQ_bdd ⟨q, hq_nn, rfl, hxq⟩).trans_lt <|
        calc (q : ℝ) < s + min (δ' : ℝ) ε := hqb
          _ ≤ s + ε := by gcongr; exact min_le_right _ _
    exact le_antisymm hle1 hle2
  exact (measurable_ratExtinctionTime hX.measurable_eval).aestronglyMeasurable.congr hae.symm

/-- **Corollary 6.1 (Expected extinction time bound)**: under `β f(1) λ(W) < δ` for concave `f`
with `f(0) = 0`, `f ≥ 0`, `extinctionTime X` is integrable and satisfies
`E[τ] ≤ (1 + log |V|) / (δ - β f(1) λ(W))`. -/
theorem cor_exact_extinction_time [Nonempty V] {P : Measure Ω} {X : ℝ≥0 → Ω → (V → Bool)}
    {ν : Measure (V → Bool)} (H : Hypergraph V) {β δ : ℝ} {f : ℝ → ℝ}
    (hβ : 0 ≤ β) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    (hX : ProbabilityTheory.IsMarkovJumpProcess P X ν
      (sisGeneratorMatrix H β δ (fun m ↦ f m))) :
    Integrable (extinctionTime X) P ∧
      ∫ ω, extinctionTime X ω ∂P ≤
        (1 + Real.log (Fintype.card V)) /
          (δ - β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue) := by
  have := hX.isProbabilityMeasure
  let γ : ℝ := δ - β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue
  have hγ : 0 < γ := sub_pos.mpr hspec
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : 0 < n := zero_lt_one.trans_le hn_ge1
  have hdecay := (thm_exact_concave_decay H hβ hf_conc hf0 hf_nonneg hX
    (fun _ ↦ measureReal_le_one)).1
  have htail_le :
      ∀ t : ℝ, 0 < t → P.real {ω | t < extinctionTime X ω} ≤ n * Real.exp (-γ * t) := by
    intro t ht
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    rw [← hcoe,
      probReal_gt_extinctionTime_eq H hβ hf_conc hf0 hf_nonneg hspec hX t.toNNReal]
    simpa [n, γ, neg_sub, sub_mul, mul_one] using hdecay t.toNNReal
  have hexp_int : IntegrableOn (fun t : ℝ ↦ n * Real.exp (-γ * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show -γ < 0 by linarith) 0).const_mul n
  have hasm := aestronglyMeasurable_extinctionTime H hβ hf_conc hf0 hf_nonneg hspec hX
  have hfin : HasFiniteIntegral (extinctionTime X) P := by
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖extinctionTime X ω‖ₑ) =
        fun ω ↦ ENNReal.ofReal (extinctionTime X ω) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (extinctionTime_nonneg X ω)]
    rw [hnorm, lintegral_eq_lintegral_meas_lt P
      (Eventually.of_forall (extinctionTime_nonneg X)) hasm.aemeasurable]
    have hmono : ∫⁻ t in Ioi 0, P {ω | t < extinctionTime X ω} ≤
        ∫⁻ t in Ioi 0, ENNReal.ofReal (n * Real.exp (-γ * t)) :=
      setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (htail_le t ht)
    exact hmono.trans_lt hexp_int.lintegral_lt_top
  have hint : Integrable (extinctionTime X) P := ⟨hasm, hfin⟩
  refine ⟨hint, ?_⟩
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall (extinctionTime_nonneg X))]
  let t₀ : ℝ := Real.log n / γ
  have ht₀ : 0 ≤ t₀ := div_nonneg (Real.log_nonneg hn_ge1) hγ.le
  have htail_int : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < extinctionTime X ω}) (Ioi 0) := by
    have hmeas_tail : Measurable (fun t : ℝ ↦ P.real {ω | t < extinctionTime X ω}) :=
      Measurable.ennreal_toReal
        (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans_lt h)
    refine hexp_int.mono' hmeas_tail.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact htail_le t ht
  have hunion : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi ht₀).symm
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (htail_int.mono_set Ioc_subset_Ioi_self)
    (htail_int.mono_set (Ioi_subset_Ioi ht₀))]
  have hpart1 : ∫ t in Ioc 0 t₀, P.real {ω | t < extinctionTime X ω} ≤ t₀ := by
    refine (setIntegral_mono_on (htail_int.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun _ _ ↦ measureReal_le_one)).trans_eq ?_
    simp [ht₀]
  have hpart2 : ∫ t in Ioi t₀, P.real {ω | t < extinctionTime X ω} ≤ 1 / γ := by
    refine (setIntegral_mono_on (htail_int.mono_set (Ioi_subset_Ioi ht₀))
      (hexp_int.mono_set (Ioi_subset_Ioi ht₀)) measurableSet_Ioi
      (fun t ht ↦ htail_le t (ht₀.trans_lt ht))).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (show -γ < 0 by linarith) t₀]
    have harg : -γ * t₀ = -Real.log n := by dsimp only [t₀]; field_simp [hγ.ne']
    rw [harg, Real.exp_neg, Real.exp_log hn_pos]
    field_simp [hn_pos.ne', hγ.ne']
  calc (∫ t in Ioc 0 t₀, P.real {ω | t < extinctionTime X ω}) +
        (∫ t in Ioi t₀, P.real {ω | t < extinctionTime X ω})
      ≤ t₀ + 1 / γ := add_le_add hpart1 hpart2
    _ = (1 + Real.log (Fintype.card V)) / γ := by dsimp only [t₀, n]; ring

end ExtinctionTimeProofs

end ConcaveSurvivalAndExtinctionTime

end Papers.arxiv_2108_05451

end
