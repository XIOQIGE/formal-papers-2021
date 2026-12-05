module

public import Papers.arxiv_2108_05091.TotalVariation

/-!
# Distributionally Robust Active Fault Diagnosis

Continuous-time nonlinear uncertain multi-model families, independent parameter probability density
conditions, and total-variation output ambiguity balls and minimax common-area game formulations,
formalizing Section II.A and Problem III.1 of Section III.A of Ioannis Tzortzis and Marios M.
Polycarpou, *Active Fault Diagnosis for a Class of Nonlinear Uncertain Systems: A Distributionally
Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `NonlinearAFDModelFamily`, `IsModelSolution`, `isModelSolution_def`, `isModelSolution_iff`,
  `modelOutputTrajectory`:
  continuous-time nonlinear uncertain multi-model family $m^{[j]}$ ($j \in \{0, \dots, n_f\}$) with
  shared input constraints, state constraints, coordinatewise `HasDerivWithinAt` solutions on
  $[0, T]$, and noisy output trajectories.
- `HasIndependentParamPDFs`, `HasIndependentParamPDFs.isProbabilityMeasure`,
  `HasIndependentParamPDFs.map_eq_pi`, `hasIndependentParamPDFs_pi_gaussianStdMeasure`:
  independent coordinate random parameters with prescribed Lebesgue probability densities and
  factorization of the joint pushforward law as a product measure `Measure.pi`.
- `tvAmbiguityBall`, `worstCaseCommonArea`, `pairwiseCommonArea_le_worstCaseCommonArea`,
  `worstCaseCommonArea_le_choose_two`, `worstCaseCommonArea_zero`, `worstCaseCommonArea_one`,
  `worstCaseCommonArea_mono`, `exists_heterogeneous_tvAmbiguity_strict_lt`,
  `tvAmbiguityResponseSet`, `robustAFD_maximin_le_minimax`,
  `robustAFD_tvAmbiguity_maximin_le_minimax`, `robustAFD_minimax_of_modelFamily`:
  total-variation output ambiguity balls, worst-case pairwise common area, exact reductions at
  zero ambiguity ($R = 0$) and unit ambiguity ($R = 1$), heterogeneous-radius monotonicity with
  strict separation witness, two-player minimax dynamic game weak duality, and the end-to-end
  Problem III.1 bridge from `NonlinearAFDModelFamily` and `HasIndependentParamPDFs`.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`):
- Section II.A, `` (lines 85–101): `NonlinearAFDModelFamily`, `IsModelSolution`,
  `modelOutputTrajectory`.
- Section II.A, Condition II.1 `` (lines 103–105): `HasIndependentParamPDFs`,
  `HasIndependentParamPDFs.map_eq_pi`.
- Section III.A, Problem III.1 ``, ``, Remark III.2, and
  two-player minimax game discussion (lines 160–178), together with Cases `(C1)` and `(C2)`
  (lines 69, 453–456): `tvAmbiguityBall`, `worstCaseCommonArea`, `worstCaseCommonArea_zero`,
  `worstCaseCommonArea_one`, `worstCaseCommonArea_mono`,
  `exists_heterogeneous_tvAmbiguity_strict_lt`, `tvAmbiguityResponseSet`,
  `robustAFD_maximin_le_minimax`, `robustAFD_tvAmbiguity_maximin_le_minimax`,
  `robustAFD_minimax_of_modelFamily`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section II.A: Continuous-time nonlinear uncertain multi-model family -/

namespace Papers.arxiv_2108_05091

/-- Continuous-time nonlinear uncertain multi-model family consisting of one faultless model
($j = 0$) and $n_f$ faulty models ($j = 1, \dots, n_f$) on $\mathbb{R}^{n_x}$ with shared control
input space $\mathbb{R}^{n_u}$, parameter space $\mathbb{R}^{n_\theta}$, output space
$\mathbb{R}^{n_y}$, and measurement noise space $\mathbb{R}^{n_v}$. -/
@[ext]
structure NonlinearAFDModelFamily (n_f n_x n_u n_θ n_y n_v : ℕ) where
  /-- Nonlinear state vector fields $g^{[j]}(x, u, \theta)$ indexed by model
  $j \in \{0, \dots, n_f\}$. -/
  dynamics : Fin (n_f + 1) → (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_θ → ℝ) → (Fin n_x → ℝ)
  /-- Model output maps $h^{[j]}(x, u, \theta, v)$ indexed by model $j \in \{0, \dots, n_f\}$. -/
  output : Fin (n_f + 1) → (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_θ → ℝ) → (Fin n_v → ℝ) →
    (Fin n_y → ℝ)
  /-- Known initial state $x_0^{[j]} \in \mathbb{R}^{n_x}$ for each model
  $j \in \{0, \dots, n_f\}$. -/
  initState : Fin (n_f + 1) → (Fin n_x → ℝ)
  /-- Admissible state constraint region $\mathcal{X} \subseteq \mathbb{R}^{n_x}$. -/
  stateConstraint : Set (Fin n_x → ℝ)
  /-- Admissible control input region $\mathcal{U} \subseteq \mathbb{R}^{n_u}$, shared across all
  models. -/
  inputConstraint : Set (Fin n_u → ℝ)

section ModelSolutions

variable {n_f n_x n_u n_θ n_y n_v : ℕ}

/-- Predicate stating that $x : \mathbb{R} \to \mathbb{R}^{n_x}$ is a valid state trajectory of
model $j$ in `M` on $[0, T]$ ($T \ge 0$) under input $u$ and parameter vector $\theta$:
$x(0) = x_0^{[j]}$, $(x(t), u(t)) \in \mathcal{X} \times \mathcal{U}$ on $[0, T]$, and
coordinatewise derivative $\dot{x}_k(t) = g_k^{[j]}(x(t), u(t), \theta)$ within $[0, T]$. -/
def IsModelSolution (M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v)
    (j : Fin (n_f + 1)) (T : ℝ) (u : ℝ → Fin n_u → ℝ) (θ : Fin n_θ → ℝ)
    (x : ℝ → Fin n_x → ℝ) : Prop :=
  0 ≤ T ∧ x 0 = M.initState j ∧
    (∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n_x,
      HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t

/-- Definitional unfolding of `IsModelSolution`. -/
theorem isModelSolution_def (M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v)
    (j : Fin (n_f + 1)) (T : ℝ) (u : ℝ → Fin n_u → ℝ) (θ : Fin n_θ → ℝ)
    (x : ℝ → Fin n_x → ℝ) :
    IsModelSolution M j T u θ x =
      (0 ≤ T ∧ x 0 = M.initState j ∧
        (∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n_x,
          HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t) := by
  rfl

@[simp, grind =]
theorem isModelSolution_iff {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} :
    IsModelSolution M j T u θ x ↔
      0 ≤ T ∧ x 0 = M.initState j ∧
        (∀ t ∈ Set.Icc 0 T, (x t, u t) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n_x,
          HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Every model solution has a nonnegative horizon $0 \le T$. -/
theorem IsModelSolution.horizon_nonneg {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} (h : IsModelSolution M j T u θ x) : 0 ≤ T := h.1

/-- Initial-state identity $x(0) = x_0^{[j]}$ for a model solution. -/
theorem IsModelSolution.init {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} (h : IsModelSolution M j T u θ x) : x 0 = M.initState j := h.2.1

/-- State-constraint membership $x(t) \in \mathcal{X}$ for $t \in [0, T]$. -/
theorem IsModelSolution.state_mem {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} (h : IsModelSolution M j T u θ x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t ∈ M.stateConstraint := (h.2.2.1 t ht).1

/-- Input-constraint membership $u(t) \in \mathcal{U}$ for $t \in [0, T]$. -/
theorem IsModelSolution.input_mem {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} (h : IsModelSolution M j T u θ x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t ∈ M.inputConstraint := (h.2.2.1 t ht).2

/-- Coordinatewise derivative law along a model solution on $[0, T]$. -/
theorem IsModelSolution.hasDerivWithinAt {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} (h : IsModelSolution M j T u θ x) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (k : Fin n_x) :
    HasDerivWithinAt (fun s ↦ x s k) (M.dynamics j (x t) (u t) θ k) (Set.Icc 0 T) t :=
  h.2.2.2 t ht k

/-- Continuity of any model solution on $[0, T]$. -/
theorem IsModelSolution.continuousOn {M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v}
    {j : Fin (n_f + 1)} {T : ℝ} {u : ℝ → Fin n_u → ℝ} {θ : Fin n_θ → ℝ}
    {x : ℝ → Fin n_x → ℝ} (h : IsModelSolution M j T u θ x) :
    ContinuousOn x (Set.Icc 0 T) :=
  continuousOn_pi.mpr fun k ↦ HasDerivWithinAt.continuousOn fun _ ht ↦ h.hasDerivWithinAt ht k

/-- Output trajectory $y^{[j]}(t) = h^{[j]}(x(t), u(t), \theta, v(t))$ induced by state trajectory
$x$, input $u$, parameter vector $\theta$, and measurement noise signal $v$. -/
def modelOutputTrajectory (M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v)
    (j : Fin (n_f + 1)) (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) (θ : Fin n_θ → ℝ)
    (v : ℝ → Fin n_v → ℝ) (t : ℝ) : Fin n_y → ℝ :=
  M.output j (x t) (u t) θ (v t)

/-- Definitional unfolding of `modelOutputTrajectory`. -/
theorem modelOutputTrajectory_def (M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v)
    (j : Fin (n_f + 1)) (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) (θ : Fin n_θ → ℝ)
    (v : ℝ → Fin n_v → ℝ) :
    modelOutputTrajectory M j x u θ v = fun t ↦ M.output j (x t) (u t) θ (v t) := by rfl

@[simp, grind =]
theorem modelOutputTrajectory_apply (M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v)
    (j : Fin (n_f + 1)) (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) (θ : Fin n_θ → ℝ)
    (v : ℝ → Fin n_v → ℝ) (t : ℝ) :
    modelOutputTrajectory M j x u θ v t = M.output j (x t) (u t) θ (v t) := by rfl

end ModelSolutions

/-! ### Section II.A & III.A: Independent parameter PDFs, TV ambiguity balls, and minimax game -/

section IndependentParamPDFs

/-- Condition that a random parameter vector $\theta : \Omega \to \mathbb{R}^{n_\theta}$ under a
measure $P$ has mutually independent coordinates $\theta_k$ whose marginal pushforward laws admit
measurable, nonnegative, unit-integral Lebesgue probability density functions $f_k$. -/
def HasIndependentParamPDFs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n_θ : ℕ}
    (θ : Ω → Fin n_θ → ℝ) (f : Fin n_θ → ℝ → ℝ) : Prop :=
  iIndepFun (fun k ω ↦ θ ω k) P ∧
    ∀ k : Fin n_θ, Measurable (f k) ∧ (∀ z, 0 ≤ f k z) ∧ Integrable (f k) volume ∧
      (∫ z, f k z = 1) ∧ P.map (fun ω ↦ θ ω k) = volume.withDensity (fun z ↦ ENNReal.ofReal (f k z))

/-- Definitional unfolding of `HasIndependentParamPDFs`. -/
theorem hasIndependentParamPDFs_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n_θ : ℕ}
    (θ : Ω → Fin n_θ → ℝ) (f : Fin n_θ → ℝ → ℝ) :
    HasIndependentParamPDFs P θ f =
      (iIndepFun (fun k ω ↦ θ ω k) P ∧
        ∀ k : Fin n_θ, Measurable (f k) ∧ (∀ z, 0 ≤ f k z) ∧ Integrable (f k) volume ∧
          (∫ z, f k z = 1) ∧
          P.map (fun ω ↦ θ ω k) = volume.withDensity (fun z ↦ ENNReal.ofReal (f k z))) := by rfl

@[simp, grind =]
theorem hasIndependentParamPDFs_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n_θ : ℕ}
    {θ : Ω → Fin n_θ → ℝ} {f : Fin n_θ → ℝ → ℝ} :
    HasIndependentParamPDFs P θ f ↔
      iIndepFun (fun k ω ↦ θ ω k) P ∧
        ∀ k : Fin n_θ, Measurable (f k) ∧ (∀ z, 0 ≤ f k z) ∧ Integrable (f k) volume ∧
          (∫ z, f k z = 1) ∧
          P.map (fun ω ↦ θ ω k) = volume.withDensity (fun z ↦ ENNReal.ofReal (f k z)) := by rfl

/-- Any measure $P$ satisfying `HasIndependentParamPDFs P θ f` is a probability measure. -/
theorem HasIndependentParamPDFs.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n_θ : ℕ} {θ : Ω → Fin n_θ → ℝ} {f : Fin n_θ → ℝ → ℝ}
    (h : HasIndependentParamPDFs P θ f) : IsProbabilityMeasure P :=
  h.1.isProbabilityMeasure

/-- Under `HasIndependentParamPDFs P θ f` and measurability of $\theta$, the joint pushforward law
$P.\mathrm{map}(\theta)$ equals the product measure
$\bigotimes_{k = 0}^{n_\theta - 1} (f_k \cdot \mathrm{volume})$. -/
theorem HasIndependentParamPDFs.map_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_θ : ℕ} {θ : Ω → Fin n_θ → ℝ} {f : Fin n_θ → ℝ → ℝ}
    (h : HasIndependentParamPDFs P θ f) (hθ : Measurable θ) :
    P.map θ = Measure.pi (fun k ↦ volume.withDensity (fun z ↦ ENNReal.ofReal (f k z))) := by
  have hcoord : ∀ k : Fin n_θ, AEMeasurable (fun ω ↦ θ ω k) P :=
    fun k ↦ ((measurable_pi_apply k).comp hθ).aemeasurable
  have hpi := h.1.map_fun_eq_pi_map hcoord
  change P.map (fun ω k ↦ θ ω k) = _
  rw [hpi]
  congr 1; ext k : 1
  exact (h.2 k).2.2.2.2

/-- Product measure of Gaussian coordinate laws `gaussianStdMeasure (μ k) (σ k)` with $\sigma_k > 0$
satisfies `HasIndependentParamPDFs` on $\Omega = \mathbb{R}^{n_\theta}$ under the identity map. -/
theorem hasIndependentParamPDFs_pi_gaussianStdMeasure {n_θ : ℕ} (μ σ : Fin n_θ → ℝ)
    (hσ : ∀ k : Fin n_θ, 0 < σ k) :
    HasIndependentParamPDFs
      (Measure.pi (fun k ↦ gaussianStdMeasure (μ k) (σ k))) id
      (fun k ↦ gaussianPDFReal (μ k) (NNReal.mk (σ k ^ 2) (sq_nonneg (σ k)))) := by
  rw [hasIndependentParamPDFs_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · simpa using iIndepFun_pi (μ := fun k ↦ gaussianStdMeasure (μ k) (σ k))
      (X := fun _ (z : ℝ) ↦ z) (fun _ ↦ aemeasurable_id)
  · have hv : NNReal.mk (σ k ^ 2) (sq_nonneg (σ k)) ≠ 0 := by
      rw [← NNReal.coe_ne_zero, NNReal.coe_mk]; exact pow_ne_zero 2 (hσ k).ne'
    refine ⟨measurable_gaussianPDFReal _ _, gaussianPDFReal_nonneg _ _,
      integrable_gaussianPDFReal _ _, integral_gaussianPDFReal_eq_one (μ k) hv, ?_⟩
    have heval :
        (Measure.pi (fun i ↦ gaussianStdMeasure (μ i) (σ i))).map (fun ω : Fin n_θ → ℝ ↦ ω k) =
          gaussianStdMeasure (μ k) (σ k) :=
      (MeasureTheory.measurePreserving_eval (fun i ↦ gaussianStdMeasure (μ i) (σ i)) k).map_eq
    dsimp only [id]
    rw [heval, gaussianStdMeasure_eq_withDensity (μ k) (hσ k)]

end IndependentParamPDFs

section TVAmbiguityAndMinimax

/-- Total-variation ambiguity ball of probability measures on $\mathbb{R}$ within normalized
total-variation radius $R$ of a nominal law $P_0$. -/
def tvAmbiguityBall (P₀ : Measure ℝ) (R : ℝ) : Set (Measure ℝ) :=
  {Q : Measure ℝ | IsProbabilityMeasure Q ∧ probTvDist Q P₀ ≤ R}

/-- Definitional unfolding of `tvAmbiguityBall`. -/
theorem tvAmbiguityBall_def (P₀ : Measure ℝ) (R : ℝ) :
    tvAmbiguityBall P₀ R = {Q : Measure ℝ | IsProbabilityMeasure Q ∧ probTvDist Q P₀ ≤ R} := by
  rfl

@[simp, grind =]
theorem mem_tvAmbiguityBall_iff {P₀ Q : Measure ℝ} {R : ℝ} :
    Q ∈ tvAmbiguityBall P₀ R ↔ IsProbabilityMeasure Q ∧ probTvDist Q P₀ ≤ R := by rfl

/-- Every probability measure $P_0$ belongs to its own `tvAmbiguityBall` for any $R \ge 0$. -/
theorem self_mem_tvAmbiguityBall (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {R : ℝ}
    (hR : 0 ≤ R) : P₀ ∈ tvAmbiguityBall P₀ R :=
  ⟨inferInstance, by rw [probTvDist_self]; exact hR⟩

/-- Monotonicity of `tvAmbiguityBall P₀ R` with respect to the ambiguity radius $R$. -/
theorem tvAmbiguityBall_mono (P₀ : Measure ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    tvAmbiguityBall P₀ R₁ ⊆ tvAmbiguityBall P₀ R₂ :=
  fun _ ⟨hQ, hdist⟩ ↦ ⟨hQ, hdist.trans hR⟩

/-- At zero ambiguity radius $R = 0$, `tvAmbiguityBall P₀ 0` collapses to the singleton `{P₀}`. -/
theorem tvAmbiguityBall_zero_eq_singleton (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    tvAmbiguityBall P₀ 0 = {P₀} := by
  ext Q
  rw [mem_tvAmbiguityBall_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hQ, hle⟩ ↦ ?_, fun hEq ↦ hEq ▸ self_mem_tvAmbiguityBall P₀ le_rfl⟩
  have hzero : probTvDist Q P₀ = 0 := le_antisymm hle (probTvDist_nonneg Q P₀)
  rw [probTvDist_def] at hzero
  exact tvDist_eq_zero_iff.mp (by linarith)

/-- For radius $R \ge 1$, `tvAmbiguityBall P₀ R` contains every probability measure on
$\mathbb{R}$. -/
theorem mem_tvAmbiguityBall_of_one_le (P₀ Q : Measure ℝ) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure Q] {R : ℝ} (hR : 1 ≤ R) :
    Q ∈ tvAmbiguityBall P₀ R :=
  ⟨inferInstance, (probTvDist_le_one Q P₀).trans hR⟩

/-- Worst-case pairwise common area across $(n_f + 1)$ models over product total-variation
ambiguity balls around nominal output distributions $P_0^{[j]}$ with radii $R^{[j]}$. -/
noncomputable def worstCaseCommonArea {n_f : ℕ} (P₀ : Fin (n_f + 1) → Measure ℝ)
    (R : Fin (n_f + 1) → ℝ) : ℝ :=
  sSup (pairwiseCommonArea ''
    {Q : Fin (n_f + 1) → Measure ℝ | ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) (R j)})

/-- Definitional unfolding of `worstCaseCommonArea`. -/
theorem worstCaseCommonArea_def {n_f : ℕ} (P₀ : Fin (n_f + 1) → Measure ℝ)
    (R : Fin (n_f + 1) → ℝ) :
    worstCaseCommonArea P₀ R =
      sSup (pairwiseCommonArea ''
        {Q : Fin (n_f + 1) → Measure ℝ | ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) (R j)}) := by rfl

/-- Nonemptiness of the product total-variation ambiguity set when each $P_0^{[j]}$ is a
probability measure and $R^{[j]} \ge 0$. -/
theorem tvAmbiguityProduct_nonempty {n_f : ℕ} (P₀ : Fin (n_f + 1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (P₀ j)] {R : Fin (n_f + 1) → ℝ} (hR : ∀ j, 0 ≤ R j) :
    ({Q : Fin (n_f + 1) → Measure ℝ | ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) (R j)}).Nonempty :=
  ⟨P₀, fun j ↦ self_mem_tvAmbiguityBall (P₀ j) (hR j)⟩

/-- Nonemptiness of the image of the product total-variation ambiguity set under
`pairwiseCommonArea` when each $P_0^{[j]}$ is a probability measure and $R^{[j]} \ge 0$. -/
theorem image_pairwiseCommonArea_tvAmbiguity_nonempty {n_f : ℕ}
    (P₀ : Fin (n_f + 1) → Measure ℝ) [∀ j, IsProbabilityMeasure (P₀ j)]
    {R : Fin (n_f + 1) → ℝ} (hR : ∀ j, 0 ≤ R j) :
    (pairwiseCommonArea ''
      {Q : Fin (n_f + 1) → Measure ℝ | ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) (R j)}).Nonempty :=
  (tvAmbiguityProduct_nonempty P₀ hR).image pairwiseCommonArea

/-- Universal `BddAbove` guard for the image of any product total-variation ambiguity set under
`pairwiseCommonArea`, bounded above by $\binom{n_f + 1}{2}$. -/
theorem bddAbove_image_pairwiseCommonArea_tvAmbiguity {n_f : ℕ}
    (P₀ : Fin (n_f + 1) → Measure ℝ) (R : Fin (n_f + 1) → ℝ) :
    BddAbove (pairwiseCommonArea ''
      {Q : Fin (n_f + 1) → Measure ℝ | ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) (R j)}) :=
  ⟨((n_f + 1).choose 2 : ℝ), by rintro _ ⟨Q, _, rfl⟩; exact pairwiseCommonArea_le_choose_two Q⟩

/-- Every feasible output-law tuple $Q$ in the product ambiguity set satisfies
`pairwiseCommonArea Q ≤ worstCaseCommonArea P₀ R`. -/
theorem le_worstCaseCommonArea_of_mem {n_f : ℕ} {P₀ Q : Fin (n_f + 1) → Measure ℝ}
    {R : Fin (n_f + 1) → ℝ} (hQ : ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) (R j)) :
    pairwiseCommonArea Q ≤ worstCaseCommonArea P₀ R := by
  rw [worstCaseCommonArea_def]
  exact le_csSup (bddAbove_image_pairwiseCommonArea_tvAmbiguity P₀ R) ⟨Q, hQ, rfl⟩

/-- Nominal lower bound `pairwiseCommonArea P₀ ≤ worstCaseCommonArea P₀ R` whenever $R^{[j]} \ge 0$
for all $j$. -/
theorem pairwiseCommonArea_le_worstCaseCommonArea {n_f : ℕ}
    (P₀ : Fin (n_f + 1) → Measure ℝ) [∀ j, IsProbabilityMeasure (P₀ j)]
    {R : Fin (n_f + 1) → ℝ} (hR : ∀ j, 0 ≤ R j) :
    pairwiseCommonArea P₀ ≤ worstCaseCommonArea P₀ R :=
  le_worstCaseCommonArea_of_mem fun j ↦ self_mem_tvAmbiguityBall (P₀ j) (hR j)

/-- Universal upper bound `worstCaseCommonArea P₀ R ≤ (n_f + 1).choose 2` when each $P_0^{[j]}$ is
a probability measure and $R^{[j]} \ge 0$. -/
theorem worstCaseCommonArea_le_choose_two {n_f : ℕ}
    (P₀ : Fin (n_f + 1) → Measure ℝ) [∀ j, IsProbabilityMeasure (P₀ j)]
    {R : Fin (n_f + 1) → ℝ} (hR : ∀ j, 0 ≤ R j) :
    worstCaseCommonArea P₀ R ≤ ((n_f + 1).choose 2 : ℝ) := by
  rw [worstCaseCommonArea_def]
  refine csSup_le (image_pairwiseCommonArea_tvAmbiguity_nonempty P₀ hR) ?_
  rintro _ ⟨Q, _, rfl⟩; exact pairwiseCommonArea_le_choose_two Q

/-- Zero-ambiguity reduction ($R = 0$): when every ambiguity radius vanishes, the worst-case
common area reduces to the nominal `pairwiseCommonArea P₀`. -/
@[simp]
theorem worstCaseCommonArea_zero {n_f : ℕ} (P₀ : Fin (n_f + 1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (P₀ j)] :
    worstCaseCommonArea P₀ 0 = pairwiseCommonArea P₀ := by
  have hset :
      {Q : Fin (n_f + 1) → Measure ℝ |
          ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) ((0 : Fin (n_f + 1) → ℝ) j)} = {P₀} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, tvAmbiguityBall_zero_eq_singleton,
      Set.mem_singleton_iff, funext_iff]
  rw [worstCaseCommonArea_def, hset, Set.image_singleton, csSup_singleton]

/-- Unit-ambiguity collapse ($R = 1$): when every model has ambiguity radius $1$, all $(n_f + 1)$
true output distributions can coincide at $P_0^{[0]}$ and `worstCaseCommonArea` attains the
combinatorial maximum $\binom{n_f + 1}{2}$. -/
@[simp]
theorem worstCaseCommonArea_one {n_f : ℕ} (P₀ : Fin (n_f + 1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (P₀ j)] :
    worstCaseCommonArea P₀ (fun _ ↦ 1) = ((n_f + 1).choose 2 : ℝ) := by
  refine le_antisymm (worstCaseCommonArea_le_choose_two P₀ fun _ ↦ zero_le_one) ?_
  let Q : Fin (n_f + 1) → Measure ℝ := fun _ ↦ P₀ 0
  have hQ_mem : ∀ j, Q j ∈ tvAmbiguityBall (P₀ j) 1 :=
    fun j ↦ mem_tvAmbiguityBall_of_one_le (P₀ j) (P₀ 0) le_rfl
  have hQ_area : pairwiseCommonArea Q = ((n_f + 1).choose 2 : ℝ) :=
    (pairwiseCommonArea_eq_choose_two_iff Q).mpr fun _ _ ↦ rfl
  rw [← hQ_area]; exact le_worstCaseCommonArea_of_mem hQ_mem

/-- Monotonicity of `worstCaseCommonArea` under componentwise enlargement of heterogeneous
ambiguity radii $0 \le R_1 \le R_2$. -/
theorem worstCaseCommonArea_mono {n_f : ℕ} (P₀ : Fin (n_f + 1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (P₀ j)] {R₁ R₂ : Fin (n_f + 1) → ℝ}
    (hR₁ : ∀ j, 0 ≤ R₁ j) (hR : R₁ ≤ R₂) :
    worstCaseCommonArea P₀ R₁ ≤ worstCaseCommonArea P₀ R₂ := by
  rw [worstCaseCommonArea_def, worstCaseCommonArea_def]
  refine csSup_le_csSup (bddAbove_image_pairwiseCommonArea_tvAmbiguity P₀ R₂)
    (image_pairwiseCommonArea_tvAmbiguity_nonempty P₀ hR₁) ?_
  exact Set.image_mono fun Q hQ j ↦ tvAmbiguityBall_mono (P₀ j) (hR j) (hQ j)

/-- Concrete heterogeneous-radius witness ($R_1^{[0]} \ne R_1^{[1]}$): for nominal laws
$P_0 = (\delta_0, \delta_1)$ and non-constant ambiguity vector $R_1 = (0, 1/2) \le R_2 = (0, 1)$,
`worstCaseCommonArea P₀ R₁` is bounded above by $1/2$ and strictly smaller than
`worstCaseCommonArea P₀ R₂ = 1`. -/
theorem exists_heterogeneous_tvAmbiguity_strict_lt :
    ∃ (P₀ : Fin 2 → Measure ℝ) (R₁ R₂ : Fin 2 → ℝ),
      (∀ j, IsProbabilityMeasure (P₀ j)) ∧
      (∀ j, 0 ≤ R₁ j) ∧ R₁ ≤ R₂ ∧ R₁ 0 ≠ R₁ 1 ∧
      worstCaseCommonArea P₀ R₁ ≤ 1 / 2 ∧
      worstCaseCommonArea P₀ R₁ < worstCaseCommonArea P₀ R₂ := by
  let P₀ : Fin 2 → Measure ℝ := fun | ⟨0, _⟩ => Measure.dirac 0 | ⟨1, _⟩ => Measure.dirac 1
  have hP₀ : ∀ j, IsProbabilityMeasure (P₀ j) := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => Measure.dirac.isProbabilityMeasure
    | ⟨_ + 2, hn⟩ => by omega
  let R₁ : Fin 2 → ℝ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 2
  let R₂ : Fin 2 → ℝ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  have hR₁_nn : ∀ j, 0 ≤ R₁ j := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => by norm_num [R₁]
    | ⟨_ + 2, hn⟩ => by omega
  have hR_le : R₁ ≤ R₂ := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => by norm_num [R₁, R₂]
    | ⟨_ + 2, hn⟩ => by omega
  have hle_half : worstCaseCommonArea P₀ R₁ ≤ 1 / 2 := by
    rw [worstCaseCommonArea_def]
    refine csSup_le (image_pairwiseCommonArea_tvAmbiguity_nonempty P₀ hR₁_nn) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ0 : Q 0 = Measure.dirac 0 := by
      have h0 : Q 0 ∈ tvAmbiguityBall (Measure.dirac 0) 0 := hQ 0
      rwa [tvAmbiguityBall_zero_eq_singleton, Set.mem_singleton_iff] at h0
    obtain ⟨hQ1_prob, hQ1_tv⟩ := mem_tvAmbiguityBall_iff.mp (hQ 1)
    change probTvDist (Q 1) (Measure.dirac 1) ≤ 1 / 2 at hQ1_tv
    rw [probTvDist_comm, probTvDist_dirac_left] at hQ1_tv
    have hunion_le : (Q 1).real ({0} ∪ {1}) ≤ 1 := by
      rw [← probReal_univ (μ := Q 1)]; exact measureReal_mono (Set.subset_univ _)
    rw [measureReal_union (by simp) (measurableSet_singleton 1)] at hunion_le
    have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_zero, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_one]; omega
    have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_one, Finset.notMem_empty, iff_false]; omega
    rw [pairwiseCommonArea_def, Fin.sum_univ_two, hI0, hI1, Finset.sum_singleton, Finset.sum_empty,
      add_zero, hQ0, probTvDist_dirac_left]
    linarith
  have hR₂_eq : worstCaseCommonArea P₀ R₂ = 1 := by
    refine le_antisymm ?_ ?_
    · simpa using worstCaseCommonArea_le_choose_two P₀ (R := R₂)
        (fun j ↦ (hR₁_nn j).trans (hR_le j))
    · let Qstar : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 0
      have hQstar : ∀ j, Qstar j ∈ tvAmbiguityBall (P₀ j) (R₂ j) := fun
        | ⟨0, _⟩ => self_mem_tvAmbiguityBall (Measure.dirac 0) le_rfl
        | ⟨1, _⟩ => mem_tvAmbiguityBall_of_one_le (Measure.dirac 1) (Measure.dirac 0) le_rfl
        | ⟨_ + 2, hn⟩ => by omega
      have harea : pairwiseCommonArea Qstar = 1 := by
        simpa using (pairwiseCommonArea_eq_choose_two_iff Qstar).mpr fun _ _ ↦ rfl
      rw [← harea]; exact le_worstCaseCommonArea_of_mem hQstar
  exact ⟨P₀, R₁, R₂, hP₀, hR₁_nn, hR_le, by norm_num [R₁], hle_half, by linarith⟩

/-- **Minimax weak duality for the two-player active fault diagnosis game**: for any nonempty set
`U_adm` of admissible control inputs and any nonempty family `Q_adm` of output-distribution
responses satisfying inner `BddBelow` and `BddAbove` guards, the maximin common area is at most
the minimax common area. -/
theorem robustAFD_maximin_le_minimax {U : Type*} {n_f : ℕ}
    {U_adm : Set U} (hU : U_adm.Nonempty)
    {Q_adm : Set (U → Fin (n_f + 1) → Measure ℝ)} (hQ : Q_adm.Nonempty)
    (hBddBelow : ∀ Q ∈ Q_adm, BddBelow ((fun u ↦ pairwiseCommonArea (Q u)) '' U_adm))
    (hBddAbove : ∀ u ∈ U_adm, BddAbove ((fun Q ↦ pairwiseCommonArea (Q u)) '' Q_adm)) :
    sSup ((fun Q ↦ sInf ((fun u ↦ pairwiseCommonArea (Q u)) '' U_adm)) '' Q_adm) ≤
      sInf ((fun u ↦ sSup ((fun Q ↦ pairwiseCommonArea (Q u)) '' Q_adm)) '' U_adm) := by
  refine csSup_le (hQ.image _) ?_
  rintro _ ⟨Q, hQ_mem, rfl⟩
  refine le_csInf (hU.image _) ?_
  rintro _ ⟨u, hu_mem, rfl⟩
  exact (csInf_le (hBddBelow Q hQ_mem) ⟨u, hu_mem, rfl⟩).trans
    (le_csSup (hBddAbove u hu_mem) ⟨Q, hQ_mem, rfl⟩)

/-- Admissible output-law response family for Player II in the active fault diagnosis minimax game:
mappings $Q : U \to (\mathrm{Fin}(n_f + 1) \to \mathrm{Measure}\,\mathbb{R})$ such that for every
admissible control $u \in U_{\mathrm{adm}}$ and model $j$, $Q(u)_j$ lies in
`tvAmbiguityBall (P₀ u j) (R j)`. -/
def tvAmbiguityResponseSet {U : Type*} {n_f : ℕ} (U_adm : Set U)
    (P₀ : U → Fin (n_f + 1) → Measure ℝ) (R : Fin (n_f + 1) → ℝ) :
    Set (U → Fin (n_f + 1) → Measure ℝ) :=
  {Q | ∀ u ∈ U_adm, ∀ j, Q u j ∈ tvAmbiguityBall (P₀ u j) (R j)}

/-- Definitional unfolding of `tvAmbiguityResponseSet`. -/
theorem tvAmbiguityResponseSet_def {U : Type*} {n_f : ℕ} (U_adm : Set U)
    (P₀ : U → Fin (n_f + 1) → Measure ℝ) (R : Fin (n_f + 1) → ℝ) :
    tvAmbiguityResponseSet U_adm P₀ R =
      {Q | ∀ u ∈ U_adm, ∀ j, Q u j ∈ tvAmbiguityBall (P₀ u j) (R j)} := by rfl

@[simp, grind =]
theorem mem_tvAmbiguityResponseSet_iff {U : Type*} {n_f : ℕ} {U_adm : Set U}
    {P₀ Q : U → Fin (n_f + 1) → Measure ℝ} {R : Fin (n_f + 1) → ℝ} :
    Q ∈ tvAmbiguityResponseSet U_adm P₀ R ↔
      ∀ u ∈ U_adm, ∀ j, Q u j ∈ tvAmbiguityBall (P₀ u j) (R j) := by rfl

/-- Specialization of the two-player active fault diagnosis minimax game to
`tvAmbiguityResponseSet U_adm P₀ R`, establishing both weak minimax duality and exact equality of
the minimax value with the outer distributionally robust objective
$\inf_{u \in U_{\mathrm{adm}}} \mathrm{worstCaseCommonArea}(P_0(u), R)$. -/
theorem robustAFD_tvAmbiguity_maximin_le_minimax {U : Type*} {n_f : ℕ}
    {U_adm : Set U} (hU : U_adm.Nonempty)
    (P₀ : U → Fin (n_f + 1) → Measure ℝ) [∀ u j, IsProbabilityMeasure (P₀ u j)]
    {R : Fin (n_f + 1) → ℝ} (hR : ∀ j, 0 ≤ R j) :
    sSup ((fun Q ↦ sInf ((fun u ↦ pairwiseCommonArea (Q u)) '' U_adm)) ''
        tvAmbiguityResponseSet U_adm P₀ R) ≤
      sInf ((fun u ↦ sSup ((fun Q ↦ pairwiseCommonArea (Q u)) ''
        tvAmbiguityResponseSet U_adm P₀ R)) '' U_adm) ∧
    sInf ((fun u ↦ sSup ((fun Q ↦ pairwiseCommonArea (Q u)) ''
        tvAmbiguityResponseSet U_adm P₀ R)) '' U_adm) =
      sInf ((fun u ↦ worstCaseCommonArea (P₀ u) R) '' U_adm) := by
  have hQ : (tvAmbiguityResponseSet U_adm P₀ R).Nonempty :=
    ⟨P₀, fun u _ j ↦ self_mem_tvAmbiguityBall (P₀ u j) (hR j)⟩
  have hBddBelow :
      ∀ Q ∈ tvAmbiguityResponseSet U_adm P₀ R,
        BddBelow ((fun u ↦ pairwiseCommonArea (Q u)) '' U_adm) := fun Q hQ_mem ↦
    ⟨0, by
      rintro _ ⟨u, hu_mem, rfl⟩
      have : ∀ j, IsProbabilityMeasure (Q u j) :=
        fun j ↦ (mem_tvAmbiguityResponseSet_iff.mp hQ_mem u hu_mem j).1
      exact pairwiseCommonArea_nonneg (Q u)⟩
  have hBddAbove :
      ∀ u ∈ U_adm,
        BddAbove ((fun Q ↦ pairwiseCommonArea (Q u)) '' tvAmbiguityResponseSet U_adm P₀ R) :=
    fun u _ ↦ ⟨((n_f + 1).choose 2 : ℝ), by
      rintro _ ⟨Q, _, rfl⟩; exact pairwiseCommonArea_le_choose_two (Q u)⟩
  refine ⟨robustAFD_maximin_le_minimax hU hQ hBddBelow hBddAbove, ?_⟩
  have hsup_eq :
      ∀ u ∈ U_adm,
        sSup ((fun Q ↦ pairwiseCommonArea (Q u)) '' tvAmbiguityResponseSet U_adm P₀ R) =
          worstCaseCommonArea (P₀ u) R := by
    intro u hu
    apply le_antisymm
    · refine csSup_le (hQ.image _) ?_
      rintro _ ⟨Q, hQ_mem, rfl⟩
      exact le_worstCaseCommonArea_of_mem (mem_tvAmbiguityResponseSet_iff.mp hQ_mem u hu)
    · rw [worstCaseCommonArea_def]
      refine csSup_le (image_pairwiseCommonArea_tvAmbiguity_nonempty (P₀ u) hR) ?_
      rintro _ ⟨q, hq, rfl⟩
      classical
      let Q : U → Fin (n_f + 1) → Measure ℝ := fun v ↦ if v = u then q else P₀ v
      have hQ_mem : Q ∈ tvAmbiguityResponseSet U_adm P₀ R := by
        rw [mem_tvAmbiguityResponseSet_iff]
        intro v _ j
        rcases eq_or_ne v u with rfl | hne
        · dsimp only [Q]; rw [ite_eq_left rfl]; exact hq j
        · dsimp only [Q]; rw [ite_eq_right hne]; exact self_mem_tvAmbiguityBall (P₀ v j) (hR j)
      have hQu : pairwiseCommonArea q = pairwiseCommonArea (Q u) := by
        dsimp only [Q]; rw [ite_eq_left rfl]
      rw [hQu]
      exact le_csSup (hBddAbove u hu) ⟨Q, hQ_mem, rfl⟩
  exact congrArg sInf (Set.image_congr hsup_eq)

/-- **Problem III.1 end-to-end model-family minimax bridge**: starting from a continuous-time
nonlinear uncertain multi-model family `M` (`NonlinearAFDModelFamily`), independent parameter PDFs
`hIndep : HasIndependentParamPDFs P_θ θ f_θ`, independent measurement noise law `P_v`, and valid
model solutions `hsol` on $[0, T]$ for all admissible inputs `u ∈ U_adm`, the nominal output laws
`P₀ u j` at measurement instant $t_m \in [0, T]$ factor through the product parameter law
`P_pi.prod P_v`, satisfy state/input constraints at $t_m$ and initial conditions, and obey
Problem III.1 weak minimax duality and exact equality with the distributionally robust worst-case
common area $\inf_{u \in U_{\mathrm{adm}}} \mathrm{worstCaseCommonArea}(P_0(u), R)$. -/
theorem robustAFD_minimax_of_modelFamily {n_f n_x n_u n_θ n_y n_v : ℕ}
    (M : NonlinearAFDModelFamily n_f n_x n_u n_θ n_y n_v) (coord : Fin n_y)
    {T t_m : ℝ} (htm : t_m ∈ Set.Icc 0 T)
    {U_adm : Set (ℝ → Fin n_u → ℝ)} (hU : U_adm.Nonempty)
    {Ω_θ : Type*} [MeasurableSpace Ω_θ] {P_θ : Measure Ω_θ} {θ : Ω_θ → Fin n_θ → ℝ}
    {f_θ : Fin n_θ → ℝ → ℝ} (hIndep : HasIndependentParamPDFs P_θ θ f_θ) (hθ : Measurable θ)
    {Ω_v : Type*} [MeasurableSpace Ω_v] (P_v : Measure Ω_v) [IsProbabilityMeasure P_v]
    (v : Ω_v → ℝ → Fin n_v → ℝ)
    (x : (ℝ → Fin n_u → ℝ) → Fin (n_f + 1) → (Fin n_θ → ℝ) → ℝ → Fin n_x → ℝ)
    (hsol : ∀ u ∈ U_adm, ∀ j ω, IsModelSolution M j T u (θ ω) (x u j (θ ω)))
    (hmeas : ∀ u ∈ U_adm, ∀ j,
      Measurable (fun p : (Fin n_θ → ℝ) × Ω_v ↦
        M.output j (x u j p.1 t_m) (u t_m) p.1 (v p.2 t_m) coord))
    {R : Fin (n_f + 1) → ℝ} (hR : ∀ j, 0 ≤ R j) :
    let P₀ : (ℝ → Fin n_u → ℝ) → Fin (n_f + 1) → Measure ℝ := fun u j ↦
      (P_θ.prod P_v).map (fun p : Ω_θ × Ω_v ↦
        modelOutputTrajectory M j (x u j (θ p.1)) u (θ p.1) (v p.2) t_m coord)
    let P_pi : Measure (Fin n_θ → ℝ) :=
      Measure.pi (fun k ↦ volume.withDensity (fun z ↦ ENNReal.ofReal (f_θ k z)))
    (∀ u ∈ U_adm, ∀ j ω,
      x u j (θ ω) 0 = M.initState j ∧
        (x u j (θ ω) t_m, u t_m) ∈ M.stateConstraint ×ˢ M.inputConstraint) ∧
    (∀ u ∈ U_adm, ∀ j,
      P₀ u j = (P_pi.prod P_v).map (fun p : (Fin n_θ → ℝ) × Ω_v ↦
        M.output j (x u j p.1 t_m) (u t_m) p.1 (v p.2 t_m) coord)) ∧
    sSup ((fun Q ↦ sInf ((fun u ↦ pairwiseCommonArea (Q u)) '' U_adm)) ''
        tvAmbiguityResponseSet U_adm P₀ R) ≤
      sInf ((fun u ↦ sSup ((fun Q ↦ pairwiseCommonArea (Q u)) ''
        tvAmbiguityResponseSet U_adm P₀ R)) '' U_adm) ∧
    sInf ((fun u ↦ sSup ((fun Q ↦ pairwiseCommonArea (Q u)) ''
        tvAmbiguityResponseSet U_adm P₀ R)) '' U_adm) =
      sInf ((fun u ↦ worstCaseCommonArea (P₀ u) R) '' U_adm) := by
  intro P₀ P_pi
  have hpart_a : ∀ u ∈ U_adm, ∀ j ω,
      x u j (θ ω) 0 = M.initState j ∧
        (x u j (θ ω) t_m, u t_m) ∈ M.stateConstraint ×ˢ M.inputConstraint := by
    intro u hu j ω
    have hs := hsol u hu j ω
    exact ⟨hs.init, hs.state_mem htm, hs.input_mem htm⟩
  have hprod_eq : (P_θ.prod P_v).map (Prod.map θ id) = P_pi.prod P_v := by
    rw [← Measure.map_prod_map P_θ P_v hθ measurable_id, hIndep.map_eq_pi hθ, Measure.map_id]
  have hpart_b : ∀ u ∈ U_adm, ∀ j,
      P₀ u j = (P_pi.prod P_v).map (fun p : (Fin n_θ → ℝ) × Ω_v ↦
        M.output j (x u j p.1 t_m) (u t_m) p.1 (v p.2 t_m) coord) := by
    intro u hu j
    rw [← hprod_eq, Measure.map_map (hmeas u hu j) (hθ.prodMap measurable_id)]
    rfl
  have hPθ_prob : IsProbabilityMeasure P_θ := hIndep.isProbabilityMeasure
  have hP₀_prob : ∀ u ∈ U_adm, ∀ j, IsProbabilityMeasure (P₀ u j) := fun u hu j ↦ by
    have hm : Measurable (fun p : Ω_θ × Ω_v ↦
        modelOutputTrajectory M j (x u j (θ p.1)) u (θ p.1) (v p.2) t_m coord) := by
      change Measurable ((fun p : (Fin n_θ → ℝ) × Ω_v ↦
        M.output j (x u j p.1 t_m) (u t_m) p.1 (v p.2 t_m) coord) ∘ Prod.map θ id)
      exact (hmeas u hu j).comp (hθ.prodMap measurable_id)
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  classical
  let P₀' : (ℝ → Fin n_u → ℝ) → Fin (n_f + 1) → Measure ℝ :=
    fun u j ↦ if u ∈ U_adm then P₀ u j else Measure.dirac 0
  have hP₀'_prob : ∀ u j, IsProbabilityMeasure (P₀' u j) := fun u j ↦ by
    dsimp only [P₀']
    split_ifs with hu
    · exact hP₀_prob u hu j
    · exact Measure.dirac.isProbabilityMeasure
  have hresp_eq : tvAmbiguityResponseSet U_adm P₀' R = tvAmbiguityResponseSet U_adm P₀ R := by
    ext Q
    simp only [mem_tvAmbiguityResponseSet_iff]
    refine ⟨fun h u hu j ↦ ?_, fun h u hu j ↦ ?_⟩
    · have hmem := h u hu j
      dsimp only [P₀'] at hmem
      rwa [ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot] at hmem
    · dsimp only [P₀']
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot]
      exact h u hu j
  have himg_eq :
      (fun u ↦ worstCaseCommonArea (P₀' u) R) '' U_adm =
        (fun u ↦ worstCaseCommonArea (P₀ u) R) '' U_adm := by
    refine Set.image_congr fun u hu ↦ ?_
    have hu_eq : P₀' u = P₀ u := funext fun j ↦ by
      dsimp only [P₀']
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot
    rw [hu_eq]
  have hgame := @robustAFD_tvAmbiguity_maximin_le_minimax _ _ _ hU P₀' hP₀'_prob _ hR
  rw [hresp_eq, himg_eq] at hgame
  exact ⟨hpart_a, hpart_b, hgame.1, hgame.2⟩

end TVAmbiguityAndMinimax

end Papers.arxiv_2108_05091
