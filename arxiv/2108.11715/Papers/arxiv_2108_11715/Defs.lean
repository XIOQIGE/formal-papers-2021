module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Son Doan, Peter E. Kloeden,
   "Attractors of Caputo fractional differential equations with triangular vector fields",
   arXiv:2108.11715 (v1), https://arxiv.org/abs/2108.11715. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.Distributions.MittagLeffler
public import PaperLib.Dynamics.Semigroup.Defs

/-!
# Core Definitions and Mittag-Leffler Estimates for Caputo FDE Attractors

This module defines the Volterra integral formulations of autonomous and non-autonomous Caputo
fractional differential equations of order $\alpha \in (0, 1)$, the dissipativity (H1) and
non-degeneracy (H2) hypotheses for scalar and product-triangular vector fields, the algebraic
$t^{-\alpha}$ convergence rate predicate, and key monotonicity, positivity, and asymptotic
properties of the Mittag-Leffler function $E_\alpha(-\lambda t^\alpha)$.

## Source correspondence

- Eq. \eqref{acfde}, \eqref{AIE} (`AttractorFDE_Revision.tex`):
  `IsCaputoVolterraSol`, `IsCaputoVolterraSolOn`.
- Section 2, hypotheses (H1)–(H2) (`AttractorFDE_Revision.tex:164-169`):
  `IsDissipativeScalar`, `IsNonDegenerateZeros`, `zeroSet`.
- Section 3, Eq. \eqref{CaputoFDE_Triangularform} and hypotheses (H1)–(H2)
  (`AttractorFDE_Revision.tex:532-547`):
  `IsDissipativeVec`, `IsProductTriangular`, `IsTriangularNonDegenerate`, `zeroSetVec`.
- Section 5, Eq. \eqref{SVIE} (`AttractorFDE_Revision.tex:673-675`):
  `IsForcingVolterraSol`.
- Section 2, Mittag-Leffler positivity, monotonicity, and $t^{-\alpha}$ asymptotics
  (`AttractorFDE_Revision.tex:203-206, 455-458, 480`):
  `mittagLefflerOne_neg_antitoneOn`, `mittagLefflerOne_monoOn_Iic`,
  `tendsto_rpow_mul_mittagLefflerOne_neg`, `mittagLefflerOne_neg_pos`,
  `exists_two_sided_rpow_bounds_mittagLefflerOne_neg`.
-/

public section

namespace Papers.arxiv_2108_11715

open MeasureTheory Set Filter Topology

/-! ### Volterra integral formulations of Caputo FDEs -/

/-- A function $x : \mathbb{R} \to E$ is a global continuous solution on $[0, \infty)$ of the
autonomous Caputo FDE ${}^C D^\alpha_{0+} x(t) = g(x(t))$ with $x(0) = x_0$, expressed in its
equivalent Volterra integral form Eq. \eqref{AIE}:
$$x(t) = x_0 + \frac{1}{\Gamma(\alpha)} \int_0^t (t - s)^{\alpha - 1} g(x(s))\,ds.$$ -/
def IsCaputoVolterraSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t ≥ (0 : ℝ), x t = x₀ + riemannLiouvilleIntegral α 0 (g ∘ x) t

/-- Characterization of `IsCaputoVolterraSol`. -/
@[simp]
lemma isCaputoVolterraSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {g : E → E} {x₀ : E} {x : ℝ → E} :
    IsCaputoVolterraSol α g x₀ x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t ≥ (0 : ℝ), x t = x₀ + riemannLiouvilleIntegral α 0 (g ∘ x) t :=
  Iff.rfl

/-- Initial value of a global Caputo Volterra solution at $t = 0$. -/
lemma IsCaputoVolterraSol.at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {g : E → E} {x₀ : E} {x : ℝ → E} (hx : IsCaputoVolterraSol α g x₀ x) :
    x 0 = x₀ := by
  have h0 := hx.2 0 le_rfl
  simpa [riemannLiouvilleIntegral_same] using h0

/-- A function $x : \mathbb{R} \to E$ is a continuous solution on $[0, T)$ (with $T > 0$) of the
autonomous Caputo FDE ${}^C D^\alpha_{0+} x(t) = g(x(t))$ with $x(0) = x_0$. -/
def IsCaputoVolterraSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : E → E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ico 0 T) ∧
    ∀ t ∈ Ico (0 : ℝ) T, x t = x₀ + riemannLiouvilleIntegral α 0 (g ∘ x) t

/-- Characterization of `IsCaputoVolterraSolOn`. -/
@[simp]
lemma isCaputoVolterraSolOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {g : E → E} {x₀ : E} {T : ℝ} {x : ℝ → E} :
    IsCaputoVolterraSolOn α g x₀ T x ↔
      ContinuousOn x (Ico 0 T) ∧
        ∀ t ∈ Ico (0 : ℝ) T, x t = x₀ + riemannLiouvilleIntegral α 0 (g ∘ x) t :=
  Iff.rfl

/-- A function $x : \mathbb{R} \to \mathbb{R}$ is a global continuous solution on $[0, \infty)$ of
the non-autonomous scalar Caputo FDE ${}^C D^\alpha_{0+} x(t) = G(t, x(t))$ with $x(0) = x_0$. -/
def IsNonAutonomousCaputoSol (α : ℝ) (G : ℝ → ℝ → ℝ) (x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t ≥ (0 : ℝ), x t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t

/-- Characterization of `IsNonAutonomousCaputoSol`. -/
@[simp]
lemma isNonAutonomousCaputoSol_iff {α : ℝ} {G : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ} :
    IsNonAutonomousCaputoSol α G x₀ x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t ≥ (0 : ℝ), x t = x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t :=
  Iff.rfl

/-- Initial value of a non-autonomous scalar Caputo solution at $t = 0$. -/
lemma IsNonAutonomousCaputoSol.at_zero {α : ℝ} {G : ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsNonAutonomousCaputoSol α G x₀ x) : x 0 = x₀ := by
  have h0 := hx.2 0 le_rfl
  simpa [riemannLiouvilleIntegral_same] using h0

/-- A function $x : \mathbb{R} \to E$ is a global continuous solution on $[0, \infty)$ of the
singular Volterra integral equation Eq. \eqref{SVIE} with continuous forcing $f$:
$$x(t) = f(t) + \frac{1}{\Gamma(\alpha)} \int_0^t (t - s)^{\alpha - 1} g(x(s))\,ds.$$ -/
def IsForcingVolterraSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : E → E) (f : ℝ → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t ≥ (0 : ℝ), x t = f t + riemannLiouvilleIntegral α 0 (g ∘ x) t

/-- Characterization of `IsForcingVolterraSol`. -/
@[simp]
lemma isForcingVolterraSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {g : E → E} {f x : ℝ → E} :
    IsForcingVolterraSol α g f x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t ≥ (0 : ℝ), x t = f t + riemannLiouvilleIntegral α 0 (g ∘ x) t :=
  Iff.rfl

/-- An autonomous Caputo Volterra solution with initial value $x_0$ is a forcing Volterra solution
for the constant forcing $f(t) \equiv x_0$. -/
lemma isCaputoVolterraSol_iff_isForcingVolterraSol_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {g : E → E} {x₀ : E} {x : ℝ → E} :
    IsCaputoVolterraSol α g x₀ x ↔ IsForcingVolterraSol α g (fun _ ↦ x₀) x :=
  Iff.rfl

/-! ### Hypotheses (H1)–(H2) and zero sets for scalar and triangular systems -/

/-- Scalar dissipativity condition (H1) from Section 2: there exist $a, b > 0$ such that
$g(x) x \le a - b x^2$ for all $x \in \mathbb{R}$. -/
def IsDissipativeScalar (g : ℝ → ℝ) : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ x : ℝ, g x * x ≤ a - b * x ^ 2

/-- Characterization of `IsDissipativeScalar`. -/
@[simp]
lemma isDissipativeScalar_iff {g : ℝ → ℝ} :
    IsDissipativeScalar g ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ x : ℝ, g x * x ≤ a - b * x ^ 2 :=
  Iff.rfl

/-- Zero set $\mathcal{N}(g) = \{x \in \mathbb{R} : g(x) = 0\}$ of a scalar vector field $g$. -/
def zeroSet (g : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | g x = 0}

/-- Membership in `zeroSet g`. -/
@[simp]
lemma mem_zeroSet {g : ℝ → ℝ} {x : ℝ} : x ∈ zeroSet g ↔ g x = 0 :=
  Iff.rfl

/-- Scalar non-degeneracy condition (H2) from Section 2: $g'(x) \ne 0$ for all
$x \in \mathcal{N}(g)$. -/
def IsNonDegenerateZeros (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ zeroSet g, deriv g x ≠ 0

/-- Characterization of `IsNonDegenerateZeros`. -/
@[simp]
lemma isNonDegenerateZeros_iff {g : ℝ → ℝ} :
    IsNonDegenerateZeros g ↔ ∀ x ∈ zeroSet g, deriv g x ≠ 0 :=
  Iff.rfl

/-- Vector dissipativity condition (H1) from Section 3: there exist $a, b > 0$ such that
$\langle x, g(x) \rangle \le a - b \|x\|^2$ for all $x \in \mathbb{R}^d$. -/
def IsDissipativeVec {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x (g x) ≤ a - b * ‖x‖ ^ 2

/-- Characterization of `IsDissipativeVec`. -/
@[simp]
lemma isDissipativeVec_iff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDissipativeVec g ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x (g x) ≤ a - b * ‖x‖ ^ 2 :=
  Iff.rfl

/-- Zero set $\mathcal{N}(g) = \{x \in \mathbb{R}^d : g(x) = 0\}$ of a vector field $g$. -/
def zeroSetVec {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | g x = 0}

/-- Membership in `zeroSetVec g`. -/
@[simp]
lemma mem_zeroSetVec {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ zeroSetVec g ↔ g x = 0 :=
  Iff.rfl

/-- Product-triangular structure from Section 3 (Eq. \eqref{CaputoFDE_Triangularform}):
$g_i(x) = h_i(x_1, \dots, x_{i-1}) f_i(x_i)$ for each $i = 1, \dots, d$. -/
def IsProductTriangular {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ)
    (f : Fin d → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    g x i = h i (fun j ↦ x ⟨j.1, j.2.trans i.2⟩) * f i (x i)

/-- Characterization of `IsProductTriangular`. -/
@[simp]
lemma isProductTriangular_iff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ}
    {f : Fin d → ℝ → ℝ} :
    IsProductTriangular g h f ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        g x i = h i (fun j ↦ x ⟨j.1, j.2.trans i.2⟩) * f i (x i) :=
  Iff.rfl

/-- Non-degeneracy condition (H2) from Section 3 for the diagonal scalar factors $f_i$:
$f_i'(u) \ne 0$ for all $u \in \mathcal{N}(f_i)$ and all $i = 1, \dots, d$. -/
def IsTriangularNonDegenerate {d : ℕ} (f : Fin d → ℝ → ℝ) : Prop :=
  ∀ i : Fin d, IsNonDegenerateZeros (f i)

/-- Characterization of `IsTriangularNonDegenerate`. -/
@[simp]
lemma isTriangularNonDegenerate_iff {d : ℕ} {f : Fin d → ℝ → ℝ} :
    IsTriangularNonDegenerate f ↔ ∀ i : Fin d, IsNonDegenerateZeros (f i) :=
  Iff.rfl

/-! ### Exact $t^{-\alpha}$ convergence rate -/

/-- Exact two-sided algebraic convergence rate $t^{-\alpha}$: a trajectory $u : \mathbb{R} \to E$
converges to $L \in E$ at rate $t^{-\alpha}$ if there exist constants $0 < c_1 \le c_2$ and
$T > 0$ such that $c_1 t^{-\alpha} \le \mathrm{dist}(u(t), L) \le c_2 t^{-\alpha}$ for all
$t \ge T$. -/
def HasAlgebraicRate {E : Type*} [PseudoMetricSpace E]
    (α : ℝ) (u : ℝ → E) (L : E) : Prop :=
  ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ T > (0 : ℝ),
    ∀ t ≥ T, c₁ * t ^ (-α) ≤ dist (u t) L ∧ dist (u t) L ≤ c₂ * t ^ (-α)

/-- Characterization of `HasAlgebraicRate`. -/
@[simp]
lemma hasAlgebraicRate_iff {E : Type*} [PseudoMetricSpace E]
    {α : ℝ} {u : ℝ → E} {L : E} :
    HasAlgebraicRate α u L ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ T > (0 : ℝ),
        ∀ t ≥ T, c₁ * t ^ (-α) ≤ dist (u t) L ∧ dist (u t) L ≤ c₂ * t ^ (-α) :=
  Iff.rfl

/-- Any function with algebraic rate $t^{-\alpha}$ ($\alpha > 0$) converges to $L$ as
$t \to \infty$. -/
lemma HasAlgebraicRate.tendsto {E : Type*} [PseudoMetricSpace E]
    {α : ℝ} (hα : 0 < α) {u : ℝ → E} {L : E} (hu : HasAlgebraicRate α u L) :
    Tendsto u atTop (𝓝 L) := by
  rcases hu with ⟨_, _, c₂, _, T, _, hbd⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun t ↦ c₂ * t ^ (-α))
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact (hbd t ht).2
  · have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    simpa only [mul_zero] using hrpow.const_mul c₂

/-! ### Mittag-Leffler monotonicity, positivity, and $t^{-\alpha}$ asymptotics -/

/-- For $\alpha \in (0, 1]$, the function $x \mapsto E_\alpha(-x)$ is antitone on $[0, \infty)$. -/
theorem mittagLefflerOne_neg_antitoneOn {α : ℝ} (hα : α ∈ Ioc 0 1) :
    AntitoneOn (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) (Ici 0) := by
  intro x hx y hy hxy
  set tx : ℝ := x ^ (1 / α)
  set ty : ℝ := y ^ (1 / α)
  have htx0 : 0 ≤ tx := Real.rpow_nonneg hx _
  have hty0 : 0 ≤ ty := Real.rpow_nonneg hy _
  have htxy : tx ≤ ty := Real.rpow_le_rpow hx hxy (div_nonneg zero_le_one hα.1.le)
  have htxα : tx ^ α = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have htyα : ty ^ α = y := by
    rw [← Real.rpow_mul hy, one_div_mul_cancel hα.1.ne', Real.rpow_one]
  have hix := ProbabilityTheory.integral_mittagLefflerPDFReal_Ioc hα zero_lt_one htx0
  have hiy := ProbabilityTheory.integral_mittagLefflerPDFReal_Ioc hα zero_lt_one hty0
  rw [neg_one_mul, htxα] at hix
  rw [neg_one_mul, htyα] at hiy
  have hle : ∫ u in Ioc (0 : ℝ) tx, ProbabilityTheory.mittagLefflerPDFReal α 1 u ≤
      ∫ u in Ioc (0 : ℝ) ty, ProbabilityTheory.mittagLefflerPDFReal α 1 u :=
    setIntegral_mono_set
      (ProbabilityTheory.integrable_mittagLefflerPDFReal hα zero_lt_one).integrableOn
      (ae_of_all _ fun u ↦ ProbabilityTheory.mittagLefflerPDFReal_nonneg hα zero_lt_one u)
      (Eventually.of_forall (Ioc_subset_Ioc_right htxy))
  linarith

/-- For $\alpha \in (0, 1]$, the function $z \mapsto E_\alpha(z)$ is monotone on $(-\infty, 0]$. -/
theorem mittagLefflerOne_monoOn_Iic {α : ℝ} (hα : α ∈ Ioc 0 1) :
    MonotoneOn (Real.mittagLefflerOne α) (Iic 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ -a := neg_nonneg.mpr ha
  have hb' : 0 ≤ -b := neg_nonneg.mpr hb
  have hba : -b ≤ -a := neg_le_neg hab
  simpa only [neg_neg] using mittagLefflerOne_neg_antitoneOn hα hb' ha' hba

/-- For $\alpha \in (0, 1)$ and $\mu > 0$,
$$\lim_{t \to \infty} t^\alpha E_\alpha(-\mu t^\alpha) = \frac{1}{\mu \Gamma(1 - \alpha)}.$$ -/
theorem tendsto_rpow_mul_mittagLefflerOne_neg {α μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ t ^ α * Real.mittagLefflerOne α (-μ * t ^ α))
      atTop (𝓝 ((μ * Real.Gamma (1 - α))⁻¹)) := by
  have hα2 : α < 2 := by linarith
  obtain ⟨C, hC, hbound⟩ := Real.exists_abs_mittagLeffler_one_neg_sub_le hα0 hα2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hCε : 0 < C / (μ ^ 2 * ε) := by positivity
  refine ⟨max 1 ((C / (μ ^ 2 * ε)) ^ (1 / α) + 1), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
  set η : ℝ := μ * t ^ α
  have hη : 0 < η := mul_pos hμ htα
  have hb := hbound η hη
  rw [← Real.mittagLefflerOne_def] at hb
  rw [Real.dist_eq]
  have heq : t ^ α * Real.mittagLefflerOne α (-μ * t ^ α) - (μ * Real.Gamma (1 - α))⁻¹ =
      t ^ α * (Real.mittagLefflerOne α (-η) - (Real.Gamma (1 - α))⁻¹ / η) := by
    have hη_ne : η ≠ 0 := hη.ne'
    have htα_ne : t ^ α ≠ 0 := htα.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    simp only [η, neg_mul]
    field_simp
  rw [heq, abs_mul, abs_of_pos htα]
  have h1 : t ^ α * |Real.mittagLefflerOne α (-η) - (Real.Gamma (1 - α))⁻¹ / η| ≤
      C / (μ * (1 + η)) := by
    calc t ^ α * |Real.mittagLefflerOne α (-η) - (Real.Gamma (1 - α))⁻¹ / η|
        ≤ t ^ α * (C / (η * (1 + η))) := by gcongr
      _ = C / (μ * (1 + η)) := by
          have hμ_ne : μ ≠ 0 := hμ.ne'
          have htα_ne : t ^ α ≠ 0 := htα.ne'
          have h1η_ne : 1 + η ≠ 0 := by linarith
          simp only [η]
          field_simp
  have h2 : C / (μ ^ 2 * ε) < t ^ α := by
    have ht' : (C / (μ ^ 2 * ε)) ^ (1 / α) < t := by
      have := le_trans (le_max_right _ _) ht
      linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hCε.le _) ht' hα0
    rwa [← Real.rpow_mul hCε.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hpow
  have h3 : C / (μ * (1 + η)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h4 : C < ε * (μ * η) := by
      have h5 : C < t ^ α * (μ ^ 2 * ε) := (div_lt_iff₀ (by positivity)).mp h2
      have h6 : t ^ α * (μ ^ 2 * ε) = ε * (μ * η) := by simp only [η]; ring
      linarith
    nlinarith [hε, hμ, hη]
  exact lt_of_le_of_lt h1 h3

/-- For $\alpha \in (0, 1]$ and $\mu > 0$, $\lim_{t \to \infty} E_\alpha(-\mu t^\alpha) = 0$.
-/
theorem tendsto_mittagLefflerOne_neg_mul_rpow {α μ : ℝ}
    (hα : α ∈ Ioc 0 1) (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-μ * t ^ α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ μ * t ^ α) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hμ (tendsto_rpow_atTop hα.1)
  have h2 := (ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop hα).comp h1
  refine h2.congr fun t ↦ ?_
  simp only [Function.comp_apply, neg_mul]

/-- Strict positivity $E_\alpha(-x) > 0$ for all $\alpha \in (0, 1)$ and $x \ge 0$. -/
theorem mittagLefflerOne_neg_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    0 < Real.mittagLefflerOne α (-x) := by
  have hα : α ∈ Ioc 0 1 := ⟨hα0, hα1.le⟩
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hlim := tendsto_rpow_mul_mittagLefflerOne_neg hα0 hα1 zero_lt_one
  rw [one_mul] at hlim
  have hpos_lim : 0 < (Real.Gamma (1 - α))⁻¹ := inv_pos.mpr hΓ
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ((Real.Gamma (1 - α))⁻¹ / 2) (by positivity)
  set T : ℝ := max (max M 1) (x ^ (1 / α) + 1)
  have hT_M : M ≤ T := le_trans (le_max_left M 1) (le_max_left _ _)
  have hT_1 : 1 ≤ T := le_trans (le_max_right M 1) (le_max_left _ _)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_1
  have hTα_pos : 0 < T ^ α := Real.rpow_pos_of_pos hT_pos α
  have hx_le : x ≤ T ^ α := by
    have h1 : x ^ (1 / α) ≤ T := by
      have := le_max_right (max M 1) (x ^ (1 / α) + 1)
      linarith
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h1 hα0.le
    rwa [← Real.rpow_mul hx, one_div_mul_cancel hα0.ne', Real.rpow_one] at h2
  have hdist := hM T hT_M
  rw [Real.dist_eq, abs_lt] at hdist
  have hT_val : 0 < T ^ α * Real.mittagLefflerOne α (-(T ^ α)) := by
    have := hdist.1
    simpa only [neg_one_mul] using (by linarith : 0 < T ^ α * Real.mittagLefflerOne α (-1 * T ^ α))
  have hE_T : 0 < Real.mittagLefflerOne α (-(T ^ α)) :=
    pos_of_mul_pos_right hT_val hTα_pos.le
  exact lt_of_lt_of_le hE_T (mittagLefflerOne_neg_antitoneOn hα hx hTα_pos.le hx_le)

/-- Two-sided $t^{-\alpha}$ asymptotic bounds for $E_\alpha(-\mu t^\alpha)$ when
$\alpha \in (0, 1)$ and $\mu > 0$. -/
theorem exists_two_sided_rpow_bounds_mittagLefflerOne_neg {α μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ T > (0 : ℝ),
      ∀ t ≥ T, c₁ * t ^ (-α) ≤ Real.mittagLefflerOne α (-μ * t ^ α) ∧
        Real.mittagLefflerOne α (-μ * t ^ α) ≤ c₂ * t ^ (-α) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  set L : ℝ := (μ * Real.Gamma (1 - α))⁻¹
  have hL : 0 < L := inv_pos.mpr (mul_pos hμ hΓ)
  have hlim := tendsto_rpow_mul_mittagLefflerOne_neg hα0 hα1 hμ
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (L / 2) (by positivity)
  refine ⟨L / 2, by positivity, 3 * L / 2, by positivity, max M 1,
    lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun t ht ↦ ?_⟩
  have htM : M ≤ t := le_trans (le_max_left M 1) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right M 1) ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
  have hdist := hM t htM
  rw [Real.dist_eq, abs_lt] at hdist
  have hinv : t ^ (-α) = (t ^ α)⁻¹ := Real.rpow_neg ht0.le α
  rw [hinv]
  constructor
  · rw [mul_inv_le_iff₀ htα, mul_comm]; linarith [hdist.1]
  · rw [le_mul_inv_iff₀ htα, mul_comm]; linarith [hdist.2]

/-- If a trajectory $u : \mathbb{R} \to E$ satisfies two-sided Mittag-Leffler bounds
$E_\alpha(-L t^\alpha) d_1 \le \mathrm{dist}(u(t), x_0) \le E_\alpha(-\gamma t^\alpha) d_2$
with $d_1, d_2, L, \gamma > 0$, then $u$ converges to $x_0$ at exact rate $t^{-\alpha}$. -/
theorem hasAlgebraicRate_of_mittagLeffler_bounds {E : Type*} [PseudoMetricSpace E]
    {α γ L d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hL : 0 < L) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {u : ℝ → E} {x₀ : E}
    (hlo : ∀ t ≥ (0 : ℝ), Real.mittagLefflerOne α (-L * t ^ α) * d₁ ≤ dist (u t) x₀)
    (hhi : ∀ t ≥ (0 : ℝ), dist (u t) x₀ ≤ Real.mittagLefflerOne α (-γ * t ^ α) * d₂) :
    HasAlgebraicRate α u x₀ := by
  obtain ⟨cL₁, hcL₁, _, _, TL, hTL, hbdL⟩ :=
    exists_two_sided_rpow_bounds_mittagLefflerOne_neg hα0 hα1 hL
  obtain ⟨_, _, cγ₂, hcγ₂, Tγ, hTγ, hbdγ⟩ :=
    exists_two_sided_rpow_bounds_mittagLefflerOne_neg hα0 hα1 hγ
  refine ⟨cL₁ * d₁, mul_pos hcL₁ hd₁, cγ₂ * d₂, mul_pos hcγ₂ hd₂, max TL Tγ,
    lt_of_lt_of_le hTL (le_max_left _ _), fun t ht ↦ ?_⟩
  have htL : TL ≤ t := le_trans (le_max_left _ _) ht
  have htγ : Tγ ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 ≤ t := le_trans hTL.le htL
  constructor
  · calc cL₁ * d₁ * t ^ (-α)
        = (cL₁ * t ^ (-α)) * d₁ := by ring
      _ ≤ Real.mittagLefflerOne α (-L * t ^ α) * d₁ := by
          gcongr; exact (hbdL t htL).1
      _ ≤ dist (u t) x₀ := hlo t ht0
  · calc dist (u t) x₀
        ≤ Real.mittagLefflerOne α (-γ * t ^ α) * d₂ := hhi t ht0
      _ ≤ (cγ₂ * t ^ (-α)) * d₂ := by
          gcongr; exact (hbdγ t htγ).2
      _ = cγ₂ * d₂ * t ^ (-α) := by ring

end Papers.arxiv_2108_11715
