module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giesl, Sigurdur Hafstein, Stefan
   Suhr, "Existence of complete Lyapunov functions with prescribed orbital derivative",
   arXiv:2107.00634 (v1), https://arxiv.org/abs/2107.00634. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import PaperLib.Dynamics.Flow.CompleteLyapunov.PlanarDipole
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_00634.FlowBox

import PaperLib.Dynamics.Flow.CompleteLyapunov.Rescaling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Critical-Level Containment, Regularity Optimality, and Completeness/Critical-Set Sharpness

This module formalizes the two examples and optimality arguments from Section 2 of
`arXiv:2107.00634v1`, together with standing-assumption-compliant counterexamples documenting the
completeness hypothesis needed in the main prescribed-orbital-derivative theorem and the strict
orbital-decrease hypothesis needed for the critical-set identity in the flow-box modification
proposition, all proved under standard Lean axioms:

1. **Strict containment of $\mathcal{R}_X$ inside critical level sets (`puncturedHorizontalField`,
   `isCompleteOn_puncturedHorizontalField`, `chainRecurrentSetOn_puncturedHorizontalField`,
   `exists_ne_zero_levelSet_eq_zero_of_isCompleteLyapunovOn`,
   `chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField`)**:
   for the smooth complete planar vector field
   $$X(x, y) = \frac{x^2 + y^2}{1 + x^2 + y^2}\, e_1$$
   on $\mathbb{R}^2$, the chain-recurrent set is $\{0\}$, yet every complete $C^l$-Lyapunov
   function $\tau : \mathbb{R}^2 \to \mathbb{R}$ ($l \ge 1$) satisfies
   $\tau(1, 0) < \tau(0, 0) < \tau(-1, 0)$ and therefore attains the critical value $\tau(0, 0)$ at
   a unit vector $p \neq 0$ along the upper unit semicircle. Hence $\{p \mid \tau(p) = \tau(0)\}$
   strictly contains $\mathcal{R}_X = \{0\}$.
2. **Optimality of $C^l$ regularity (`horizontalShearField`,
   `apply_horizontalShear_shift_sub_eq_neg`, `contDiffOn_shear_profile_of_prescribed_lyapunov`,
   `not_contDiffOn_succ_of_nowhere_contDiffOn_succ`)**:
   for a horizontal shear vector field $X(x, y) = \chi(y) e_1$ on $\mathbb{R}^2$ with $C^l$
   profile $\chi : \mathbb{R} \to (0, \infty)$ ($l \ge 1$), the global flow is
   $\Phi_t(x, y) = (x + t \chi(y), y)$ with $\mathcal{R}_X = \emptyset$. If $\tau_K : \mathbb{R}^2
   \to \mathbb{R}$ has orbital derivative $\dot{\tau}_K \equiv -1$ on $K = [0, 1] \times [0, 1]$
   and is $C^{l+1}$ on any nonempty open subset $V \subseteq K$, the one-dimensional $C^{l+1}$
   implicit function theorem applied to two nearby level curves in $V$ expresses $\chi$ locally as
   $t_0^{-1}(\varphi_1 - \varphi_0)$ and forces $\chi$ to be $C^{l+1}$ on a nonempty open interval
   $(a, b)$. Consequently, when $\chi$ is nowhere $C^{l+1}$, no function $\tau_K$ with
   $\dot{\tau}_K|_K \equiv -1$ can be $C^{l+1}$ on any nonempty open subset of $K$.
3. **Completeness sharpness (`not_exists_prescribed_lyapunov_planarDipole`)**:
   the smooth incomplete polynomial vector field `ODE.planarDipoleField` on $U = \mathbb{R}^2$
   satisfies every literal hypothesis of the un-repaired prescribed-orbital-derivative theorem on
   $K = \{(-1, 0)\} \subseteq \mathbb{R}^2 \setminus \mathcal{R}_X$ with $g \equiv -1$, yet admits
   no $C^1$ function $\tau_K$ with $\dot{\tau}_K \le 0$ on $\mathbb{R}^2$ and
   $\dot{\tau}_K(-1, 0) = -1$ (and hence no complete $C^l$-Lyapunov function for any $l \ge 1$).
4. **Critical-set sharpness (`not_exists_modified_lyapunov_criticalSet_cubicDrift`)**:
   for the complete unit drift $X \equiv e_0$ on $U = \mathbb{R}^1$, the smooth function
   $\tau(x) = -(x_0 - 100)^3$ is a genuine complete $C^\infty$-Lyapunov function satisfying every
   literal hypothesis of the flow-box modification proposition on $K = \{0\}$ with single-box cover
   $V_0 = W_0 = \{0\}$ at level $s_0 = 100^3$, yet any function $\overline{\tau}_K$ agreeing with
   $\tau$ outside $\mathcal{W}_{s_0, 2} = (-2, 2)$ retains the critical point $100 e_0 \notin
   \mathcal{R}_X = \emptyset$.

## Main declarations

* `Papers.arxiv_2107_00634.puncturedHorizontalField`,
  `Papers.arxiv_2107_00634.contDiff_puncturedHorizontalField`,
  `Papers.arxiv_2107_00634.isCompleteOn_puncturedHorizontalField`,
  `Papers.arxiv_2107_00634.chainRecurrentSetOn_puncturedHorizontalField`,
  `Papers.arxiv_2107_00634.exists_ne_zero_levelSet_eq_zero_of_isCompleteLyapunovOn`,
  `Papers.arxiv_2107_00634.chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField`
* `Papers.arxiv_2107_00634.horizontalShearField`,
  `Papers.arxiv_2107_00634.contDiff_horizontalShearField`,
  `Papers.arxiv_2107_00634.isCompleteOn_horizontalShearField`,
  `Papers.arxiv_2107_00634.localFlow_horizontalShearField`,
  `Papers.arxiv_2107_00634.chainRecurrentSetOn_horizontalShearField_eq_empty`,
  `Papers.arxiv_2107_00634.apply_horizontalShear_shift_sub_eq_neg`,
  `Papers.arxiv_2107_00634.contDiffOn_shear_profile_of_prescribed_lyapunov`,
  `Papers.arxiv_2107_00634.not_contDiffOn_succ_of_nowhere_contDiffOn_succ`
* `Papers.arxiv_2107_00634.not_exists_prescribed_lyapunov_planarDipole`
* `Papers.arxiv_2107_00634.not_exists_modified_lyapunov_criticalSet_cubicDrift`

## Source correspondence

* Source preprint: `arXiv:2107.00634v1`, Section 2 (``):
  * Remark 2.8 (lines 225–234, critical levels strictly larger than chain-transitive components):
    `puncturedHorizontalField`, `contDiff_puncturedHorizontalField`,
    `isCompleteOn_puncturedHorizontalField`, `chainRecurrentSetOn_puncturedHorizontalField`,
    `exists_ne_zero_levelSet_eq_zero_of_isCompleteLyapunovOn`,
    `chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField`.
  * Remark 2.11(b) and equation `\eqref{OPTREG}` (lines 270–305, optimality of $C^l$ regularity on
    horizontal shear flows): `horizontalShearField`, `localFlow_horizontalShearField`,
    `chainRecurrentSetOn_horizontalShearField_eq_empty`, `apply_horizontalShear_shift_sub_eq_neg`,
    `contDiffOn_shear_profile_of_prescribed_lyapunov`,
    `not_contDiffOn_succ_of_nowhere_contDiffOn_succ`.

## Formalization Notes

* `arXiv:2107.00634v1`, Theorem 2.10 (``, lines 246–255) and Remark 2.11(a)
  (``, lines 259–267): Theorem 2.10 omits completeness of the local flow of $X$ from its
  hypotheses, relying on Remark 2.11(a), which states that for every continuous positive function
  $f : U \to (0, \infty)$ the chain-recurrent sets of $X$ and $f X$ coincide and reduces the claim
  to a complete rescaling $f X$ with $f|_K \equiv 1$. When $X$ has finite-time blowup, any positive
  factor $f$ rendering $f X$ complete decays near the blowup orbits and can create new asymptotic
  $(\varepsilon, T)$-chains so that $\mathcal{R}_X \neq \mathcal{R}_{f X}$ (refuted unconditionally
  on `ODE.planarDipoleField` by `not_chainRecurrentSetOn_smul_eq_of_planarDipole` in
  `Papers.arxiv_2107_00634.MainTheorem`; contrast the bounded-rescaling invariance
  `ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd` in
  `PaperLib.Dynamics.Flow.CompleteLyapunov.Rescaling`) and complete Lyapunov functions for
  $f X$ do not descend to $X$, as witnessed on $U = \mathbb{R}^2$ by
  `not_exists_prescribed_lyapunov_planarDipole`. Requiring `ODE.IsCompleteOn U X` (or stating the
  conclusion for the complete positive rescaling $f X$ relative to $\mathcal{R}_{f X}$) restores
  Theorem 2.10.
* `arXiv:2107.00634v1`, Proposition 3.1(iii) (``, lines 357–365): Proposition 3.1 assumes
  an arbitrary complete $C^l$-Lyapunov function $\tau$ satisfying the flow-box bound `\eqref{E2}`
  and asserts both (i) $\overline{\tau}_K = \tau$ outside $\bigcup_i \mathcal{W}_{s_i, i+1}$ and
  (iii) $\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} = \mathcal{R}_X$. Under Definitions 2.5
  and 2.7, $\tau$ may strictly decrease along orbits while possessing an inflection point outside
  $\mathcal{R}_X \cup \bigcup_i \mathcal{W}_{s_i, i+1}$ where $\nabla \tau = 0$, which
  $\overline{\tau}_K$ inherits by (i); see `not_exists_modified_lyapunov_criticalSet_cubicDrift`.
  Assuming in addition that the input $\tau$ satisfies $\dot{\tau} < 0$ on
  $U \setminus \mathcal{R}_X$ (which holds for the smooth complete Lyapunov function $\tau'$
  supplied prior to Proposition 3.1, cf. Remark 2.9, line 238) restores conclusion (iii).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2107_00634

/-! ### 1. Critical-level strict containment (`puncturedHorizontalField`) -/

section CriticalLevelContainment

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun s : ℝ ↦ (![f s, g s] : Fin 2 → ℝ)) ![f', g'] t :=
    hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

private lemma tendsto_toLp_fin2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)))
      l (𝓝 (WithLp.toLp 2 ![a, b])) := by
  have hpi : Tendsto (fun x ↦ (![f x, g x] : Fin 2 → ℝ)) l (𝓝 ![a, b]) :=
    tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.tendsto _).comp hpi

private lemma toLp_zero_zero :
    (WithLp.toLp 2 ![(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  fin_cases i <;> rfl

private lemma eq_toLp_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    p = WithLp.toLp 2 ![p 0, p 1] := by
  ext i
  fin_cases i <;> rfl

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  rw [div_le_div_iff₀ ha1 hb1]
  linarith

/-- Smooth bounded horizontal vector field
$$X(p) = \frac{\|p\|^2}{1 + \|p\|^2}\, e_0$$
on $\mathbb{R}^2$, vanishing exclusively at the origin. -/
def puncturedHorizontalField (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) • EuclideanSpace.single 0 1

/-- Definitional expansion of `puncturedHorizontalField`. -/
lemma puncturedHorizontalField_def (p : EuclideanSpace ℝ (Fin 2)) :
    puncturedHorizontalField p =
      (‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) • EuclideanSpace.single 0 1 := by rfl

/-- First coordinate of `puncturedHorizontalField`. -/
@[simp, grind =]
lemma puncturedHorizontalField_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    puncturedHorizontalField p 0 = ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2) := by
  simp [puncturedHorizontalField]

/-- Second coordinate of `puncturedHorizontalField`. -/
@[simp, grind =]
lemma puncturedHorizontalField_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    puncturedHorizontalField p 1 = 0 := by
  simp [puncturedHorizontalField]

/-- The origin is an equilibrium of `puncturedHorizontalField`. -/
@[simp, grind =]
lemma puncturedHorizontalField_zero : puncturedHorizontalField 0 = 0 := by
  simp [puncturedHorizontalField]

/-- Even symmetry $X(-p) = X(p)$ of `puncturedHorizontalField`. -/
@[simp, grind =]
lemma puncturedHorizontalField_neg (p : EuclideanSpace ℝ (Fin 2)) :
    puncturedHorizontalField (-p) = puncturedHorizontalField p := by
  simp [puncturedHorizontalField]

/-- `puncturedHorizontalField` vanishes at $p$ if and only if $p = 0$. -/
theorem puncturedHorizontalField_eq_zero_iff {p : EuclideanSpace ℝ (Fin 2)} :
    puncturedHorizontalField p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    have h0 : puncturedHorizontalField p 0 = 0 := by rw [hp]; simp
    rw [puncturedHorizontalField_apply_zero] at h0
    have hden : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
    have hsq : ‖p‖ ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact puncturedHorizontalField_zero

/-- Global unit norm bound `‖puncturedHorizontalField p‖ ≤ 1` on $\mathbb{R}^2$. -/
theorem norm_puncturedHorizontalField_le_one (p : EuclideanSpace ℝ (Fin 2)) :
    ‖puncturedHorizontalField p‖ ≤ 1 := by
  rw [puncturedHorizontalField_def, norm_smul, PiLp.norm_single, norm_one, mul_one]
  have hnonneg : 0 ≤ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- Smoothness ($C^\infty$) of `puncturedHorizontalField` on $\mathbb{R}^2$. -/
theorem contDiff_puncturedHorizontalField : ContDiff ℝ (⊤ : ℕ∞) puncturedHorizontalField := by
  have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖p‖ ^ 2) :=
    contDiff_const.add hnsq
  have hcoef : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) :=
    hnsq.div hden fun p ↦ by positivity
  exact hcoef.smul contDiff_const

/-- `puncturedHorizontalField` is $C^l$ on every subset $U \subseteq \mathbb{R}^2$. -/
theorem contDiffOn_puncturedHorizontalField {l : ℕ∞} (U : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ l puncturedHorizontalField U :=
  (contDiff_puncturedHorizontalField.of_le (by exact_mod_cast le_top)).contDiffOn

/-- Global completeness of `puncturedHorizontalField` on $\mathbb{R}^2$, proved via the proper
logarithmic exhaustion $\psi(p) = \log(1 + \|p\|^2)$. -/
theorem isCompleteOn_puncturedHorizontalField :
    ODE.IsCompleteOn Set.univ puncturedHorizontalField := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.log (1 + ‖x‖ ^ 2)
  have hψ_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt ψ ((1 + ‖x‖ ^ 2)⁻¹ • toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x := by
    intro x
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2) =
        fun y ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 1 := by
      funext y
      ring
    have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x)) x := by
      rw [hfn]
      exact hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_mul_norm_sq_add 2 1 x)
    exact hquad.log (by positivity)
  refine ODE.isCompleteOn_of_proper_fderiv_bdd isOpen_univ
    (contDiffOn_puncturedHorizontalField Set.univ)
    (fun x _ ↦ (hψ_fderiv x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ Real.log_nonneg (by linarith [sq_nonneg ‖x‖]))
    (fun M hM ↦ ?_)
    ⟨1, zero_le_one, fun x _ ↦ ?_⟩
  · have hexp_ge : 1 ≤ Real.exp M := Real.one_le_exp hM
    have hsub_eq : {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) | ψ x ≤ M} =
        Metric.closedBall 0 (Real.sqrt (Real.exp M - 1)) := by
      ext x
      simp only [ψ, mem_univ, true_and, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
      have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
      rw [Real.log_le_iff_le_exp h1x]
      constructor
      · intro hle
        have hsq : ‖x‖ ^ 2 ≤ Real.exp M - 1 := by linarith
        exact Real.le_sqrt_of_sq_le hsq
      · intro hle
        have hsq : ‖x‖ ^ 2 ≤ Real.exp M - 1 :=
          (Real.le_sqrt (norm_nonneg x) (by linarith)).mp hle
        linarith
    rw [hsub_eq]
    exact isCompact_closedBall 0 _
  · rw [(hψ_fderiv x).fderiv]
    simp only [smul_apply, toDual_apply_apply, smul_eq_mul, real_inner_smul_left]
    have hden_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hden_pos), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |⟪x, puncturedHorizontalField x⟫_ℝ| ≤ ‖x‖ * ‖puncturedHorizontalField x‖ :=
      abs_real_inner_le_norm x _
    have hY_le : ‖puncturedHorizontalField x‖ ≤ 1 := norm_puncturedHorizontalField_le_one x
    have h2x_le : 2 * ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖x‖)]
    have hprod : 2 * |⟪x, puncturedHorizontalField x⟫_ℝ| ≤ 1 + ‖x‖ ^ 2 := by
      calc 2 * |⟪x, puncturedHorizontalField x⟫_ℝ|
          ≤ 2 * (‖x‖ * ‖puncturedHorizontalField x‖) := by linarith
        _ ≤ 2 * (‖x‖ * 1) := by nlinarith [norm_nonneg x]
        _ = 2 * ‖x‖ := by ring
        _ ≤ 1 + ‖x‖ ^ 2 := h2x_le
    calc (1 + ‖x‖ ^ 2)⁻¹ * (2 * |⟪x, puncturedHorizontalField x⟫_ℝ|)
        ≤ (1 + ‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hden_pos.le)
      _ = 1 := inv_mul_cancel₀ hden_pos.ne'

private lemma localFlow_puncturedHorizontalField_zero_right (t : ℝ) :
    ODE.localFlow Set.univ puncturedHorizontalField t 0 = 0 := by
  have hsol := ODE.subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (contDiffOn_puncturedHorizontalField Set.univ) isOpen_univ ordConnected_univ (mem_univ 0) rfl
    (fun s _ ↦ ⟨mem_univ _, by rw [puncturedHorizontalField_zero]; exact hasDerivAt_const s 0⟩)
  exact (hsol.2 (mem_univ t)).symm

private lemma localFlow_puncturedHorizontalField_ne_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ 0) (t : ℝ) :
    ODE.localFlow Set.univ puncturedHorizontalField t p ≠ 0 := by
  intro h0
  have hback := isCompleteOn_puncturedHorizontalField.localFlow_add isOpen_univ
    (contDiffOn_puncturedHorizontalField Set.univ) t (-t) (mem_univ p)
  rw [h0, localFlow_puncturedHorizontalField_zero_right, add_neg_cancel,
    ODE.localFlow_zero] at hback
  exact hp hback.symm

private lemma hasDerivAt_localFlow_puncturedHorizontalField_coord
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ ODE.localFlow Set.univ puncturedHorizontalField s p i)
      (puncturedHorizontalField (ODE.localFlow Set.univ puncturedHorizontalField t p) i) t := by
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := isCompleteOn_puncturedHorizontalField.hasDerivAt_localFlow isOpen_univ
    (contDiffOn_puncturedHorizontalField Set.univ) t (mem_univ p)
  exact proj.hasFDerivAt.comp_hasDerivAt t hd

private lemma localFlow_puncturedHorizontalField_apply_one (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ODE.localFlow Set.univ puncturedHorizontalField t p 1 = p 1 := by
  let g : ℝ → ℝ := fun s ↦ ODE.localFlow Set.univ puncturedHorizontalField s p 1
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    simpa [g] using hasDerivAt_localFlow_puncturedHorizontalField_coord p 1 s
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hg_diff (fun s ↦ (hg_deriv s).deriv) t 0
  simpa [g] using hconst

private lemma monotone_localFlow_puncturedHorizontalField_zero
    (p : EuclideanSpace ℝ (Fin 2)) :
    Monotone (fun s : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField s p 0) := by
  have hd := hasDerivAt_localFlow_puncturedHorizontalField_coord p 0
  refine monotone_of_deriv_nonneg (fun s ↦ (hd s).differentiableAt) fun s ↦ ?_
  rw [(hd s).deriv, puncturedHorizontalField_apply_zero]
  positivity

private lemma strictMono_localFlow_puncturedHorizontalField_zero
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    StrictMono (fun s : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField s p 0) := by
  have hd := hasDerivAt_localFlow_puncturedHorizontalField_coord p 0
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(hd s).deriv, puncturedHorizontalField_apply_zero]
  have hne : ODE.localFlow Set.univ puncturedHorizontalField s p ≠ 0 :=
    localFlow_puncturedHorizontalField_ne_zero hp s
  have hpos : 0 < ‖ODE.localFlow Set.univ puncturedHorizontalField s p‖ :=
    norm_pos_iff.mpr hne
  positivity

private lemma norm_ge_of_abs_coord_zero_ge {q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ |q 0|) :
    r ^ 2 / (1 + r ^ 2) ≤ ‖q‖ ^ 2 / (1 + ‖q‖ ^ 2) := by
  have h0_le : |q 0| ≤ ‖q‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 0
  have hsq : r ^ 2 ≤ ‖q‖ ^ 2 := by
    have := hr.trans h0_le
    nlinarith
  exact div_one_add_mono (sq_nonneg r) hsq

private lemma localFlow_puncturedHorizontalField_zero_add_bound
    {z : EuclideanSpace ℝ (Fin 2)} {r t : ℝ} (hr0 : 0 ≤ r) (ht : 0 ≤ t)
    (hstay : ∀ s ∈ Icc 0 t,
      r ≤ |ODE.localFlow Set.univ puncturedHorizontalField s z 0|) :
    z 0 + (r ^ 2 / (1 + r ^ 2)) * t ≤
      ODE.localFlow Set.univ puncturedHorizontalField t z 0 := by
  let c : ℝ := r ^ 2 / (1 + r ^ 2)
  let φ : ℝ → ℝ := fun s ↦ ODE.localFlow Set.univ puncturedHorizontalField s z 0 - c * s
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (puncturedHorizontalField (ODE.localFlow Set.univ puncturedHorizontalField s z) 0 - c) s := by
    intro s
    exact (hasDerivAt_localFlow_puncturedHorizontalField_coord z 0 s).sub
      (((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c))
  have hmono : MonotoneOn φ (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs_mem : s ∈ Icc 0 t := interior_subset hs
        rw [(hderiv s).deriv, puncturedHorizontalField_apply_zero]
        have hge := norm_ge_of_abs_coord_zero_ge hr0 (hstay s hs_mem)
        dsimp only [c]
        linarith
  have hle : φ 0 ≤ φ t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ] at hle
  rw [ODE.localFlow_zero, mul_zero, sub_zero] at hle
  linarith

/-- The continuous-gauge chain-recurrent set of `puncturedHorizontalField` on $\mathbb{R}^2$ is
the singleton $\{0\}$. -/
theorem chainRecurrentSetOn_puncturedHorizontalField :
    ODE.chainRecurrentSetOn Set.univ puncturedHorizontalField = {0} := by
  ext p
  simp only [ODE.mem_chainRecurrentSetOn_iff, mem_singleton_iff]
  constructor
  · intro hp
    rw [ODE.isChainRecurrentOn_iff] at hp
    by_contra hp0
    rcases le_or_gt 0 (p 0) with hp_nonneg | hp_neg
    · have hlt1 : p 0 < ODE.localFlow Set.univ puncturedHorizontalField 1 p 0 := by
        simpa using strictMono_localFlow_puncturedHorizontalField_zero hp0 zero_lt_one
      let δ : ℝ := ODE.localFlow Set.univ puncturedHorizontalField 1 p 0 - p 0
      have hδ : 0 < δ := sub_pos.mpr hlt1
      let r : ℝ := δ / 2
      have hr : 0 < r := half_pos hδ
      let c₀ : ℝ := r ^ 2 / (1 + r ^ 2)
      have hc₀ : 0 < c₀ := by positivity
      let ε₀ : ℝ := min r c₀
      have hε₀ : 0 < ε₀ := lt_min hr hc₀
      obtain ⟨m, pts, times, hch, h0, hm⟩ :=
        hp.2 1 one_pos (fun _ ↦ ε₀) continuousOn_const (fun _ _ ↦ hε₀)
      have hcoord_jump : ∀ i < m,
          ODE.localFlow Set.univ puncturedHorizontalField (times i) (pts i) 0 - ε₀ ≤
            pts (i + 1) 0 := by
        intro i hi
        have hd := hch.dist_le hi
        have hpi : |ODE.localFlow Set.univ puncturedHorizontalField (times i) (pts i) 0 -
            pts (i + 1) 0| ≤
            dist (ODE.localFlow Set.univ puncturedHorizontalField (times i) (pts i))
              (pts (i + 1)) := by
          rw [dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
            (ODE.localFlow Set.univ puncturedHorizontalField (times i) (pts i) - pts (i + 1)) 0
        linarith [(abs_le.mp (hpi.trans hd)).2]
      have hind : ∀ k, 1 ≤ k → k ≤ m → p 0 + r ≤ pts k 0 := by
        intro k hk1 hkm
        induction k with
        | zero => omega
        | succ k ih =>
          have hk_lt : k < m := hkm
          have hti : 1 ≤ times k := hch.le_time hk_lt
          have hjump := hcoord_jump k hk_lt
          by_cases hk0 : k = 0
          · subst hk0
            rw [h0] at hjump
            have hmon : ODE.localFlow Set.univ puncturedHorizontalField 1 p 0 ≤
                ODE.localFlow Set.univ puncturedHorizontalField (times 0) p 0 :=
              monotone_localFlow_puncturedHorizontalField_zero p hti
            have hε_le : ε₀ ≤ r := min_le_left _ _
            dsimp only [r, δ] at hε_le ⊢
            linarith
          · have hprev : p 0 + r ≤ pts k 0 := ih (Nat.pos_of_ne_zero hk0) hk_lt.le
            have hstay : ∀ s ∈ Icc 0 (times k),
                r ≤ |ODE.localFlow Set.univ puncturedHorizontalField s (pts k) 0| := by
              intro s hs
              have hge : pts k 0 ≤ ODE.localFlow Set.univ puncturedHorizontalField s (pts k) 0 := by
                simpa using monotone_localFlow_puncturedHorizontalField_zero (pts k) hs.1
              have hpos_s : r ≤ ODE.localFlow Set.univ puncturedHorizontalField s (pts k) 0 := by
                linarith
              exact hpos_s.trans (le_abs_self _)
            have hadv := localFlow_puncturedHorizontalField_zero_add_bound hr.le
              (zero_le_one.trans hti) hstay
            have hct : c₀ ≤ c₀ * times k := by
              dsimp only [c₀] at hadv ⊢
              nlinarith
            have hε_le : ε₀ ≤ c₀ := min_le_right _ _
            dsimp only [c₀] at hadv
            linarith
      have hfin := hind m hch.one_le le_rfl
      rw [hm] at hfin
      linarith
    · let a : ℝ := p 0 / 2
      let r : ℝ := -a
      have hr : 0 < r := by dsimp only [r, a]; linarith
      let c₁ : ℝ := r ^ 2 / (1 + r ^ 2)
      have hc₁ : 0 < c₁ := by positivity
      have hstep_all : ∀ (z : EuclideanSpace ℝ (Fin 2)) {t : ℝ}, 1 ≤ t →
          min a (z 0 + c₁) ≤ ODE.localFlow Set.univ puncturedHorizontalField t z 0 := by
        intro z t ht
        by_cases hta : a ≤ ODE.localFlow Set.univ puncturedHorizontalField t z 0
        · exact (min_le_left _ _).trans hta
        · push Not at hta
          have hstay : ∀ s ∈ Icc 0 t,
              r ≤ |ODE.localFlow Set.univ puncturedHorizontalField s z 0| := by
            intro s hs
            have hle_t : ODE.localFlow Set.univ puncturedHorizontalField s z 0 ≤
                ODE.localFlow Set.univ puncturedHorizontalField t z 0 :=
              monotone_localFlow_puncturedHorizontalField_zero z hs.2
            have hneg_s : ODE.localFlow Set.univ puncturedHorizontalField s z 0 < a :=
              hle_t.trans_lt hta
            have hge_r : r ≤ -ODE.localFlow Set.univ puncturedHorizontalField s z 0 := by
              dsimp only [r]
              linarith
            exact hge_r.trans (neg_le_abs _)
          have hadv := localFlow_puncturedHorizontalField_zero_add_bound hr.le
            (zero_le_one.trans ht) hstay
          have hct : c₁ ≤ c₁ * t := by nlinarith
          dsimp only [c₁] at hadv
          exact (min_le_right _ _).trans (by linarith)
      let ε₁ : ℝ := min (r / 2) (c₁ / 2)
      have hε₁ : 0 < ε₁ := lt_min (half_pos hr) (half_pos hc₁)
      let α : ℝ := min (a - ε₁) (p 0 + c₁ / 2)
      have hp_lt_α : p 0 < α := by
        have hε_r : ε₁ ≤ r / 2 := min_le_left _ _
        refine lt_min ?_ (by linarith)
        dsimp only [a, r] at hε_r ⊢
        linarith
      obtain ⟨m, pts, times, hch, h0, hm⟩ :=
        hp.2 1 one_pos (fun _ ↦ ε₁) continuousOn_const (fun _ _ ↦ hε₁)
      have hind : ∀ k, 1 ≤ k → k ≤ m → α ≤ pts k 0 := by
        intro k hk1 hkm
        induction k with
        | zero => omega
        | succ k ih =>
          have hk_lt : k < m := hkm
          have hti : 1 ≤ times k := hch.le_time hk_lt
          have hd := hch.dist_le hk_lt
          have hpi : |ODE.localFlow Set.univ puncturedHorizontalField (times k) (pts k) 0 -
              pts (k + 1) 0| ≤
              dist (ODE.localFlow Set.univ puncturedHorizontalField (times k) (pts k))
                (pts (k + 1)) := by
            rw [dist_eq_norm]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
              (ODE.localFlow Set.univ puncturedHorizontalField (times k) (pts k) - pts (k + 1)) 0
          have hjump : ODE.localFlow Set.univ puncturedHorizontalField (times k) (pts k) 0 - ε₁ ≤
              pts (k + 1) 0 := by
            linarith [(abs_le.mp (hpi.trans hd)).2]
          have hp_le_ptsk : p 0 ≤ pts k 0 := by
            by_cases hk0 : k = 0
            · subst hk0; rw [h0]
            · exact hp_lt_α.le.trans (ih (Nat.pos_of_ne_zero hk0) hk_lt.le)
          have hfl := hstep_all (pts k) hti
          have hε_c : ε₁ ≤ c₁ / 2 := min_le_right _ _
          rcases le_total a (pts k 0 + c₁) with hmin | hmin
          · rw [min_eq_left hmin] at hfl
            exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right hmin] at hfl
            exact (min_le_right _ _).trans (by linarith)
      have hfin := hind m hch.one_le le_rfl
      rw [hm] at hfin
      linarith
  · rintro rfl
    exact ODE.isChainRecurrentOn_of_eq_zero isOpen_univ
      (contDiffOn_puncturedHorizontalField Set.univ) (mem_univ 0) puncturedHorizontalField_zero

private lemma localFlow_puncturedHorizontalField_neg_symm (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ODE.localFlow Set.univ puncturedHorizontalField t (-p) =
      -ODE.localFlow Set.univ puncturedHorizontalField (-t) p := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ -ODE.localFlow Set.univ puncturedHorizontalField (-s) p
  have hγ0 : γ 0 = -p := by simp [γ]
  have hγ_sol : ∀ s ∈ (Set.univ : Set ℝ),
      γ s ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        HasDerivAt γ (puncturedHorizontalField (γ s)) s := by
    intro s _
    refine ⟨mem_univ _, ?_⟩
    have hd := (isCompleteOn_puncturedHorizontalField.hasDerivAt_localFlow isOpen_univ
      (contDiffOn_puncturedHorizontalField Set.univ) (-s) (mem_univ p)).scomp s
      (hasDerivAt_id s).neg
    have hd_neg := hd.fun_neg
    simpa only [Function.comp_def, γ, neg_one_smul, neg_neg, puncturedHorizontalField_neg]
      using hd_neg
  exact ((ODE.subset_localFlowDomain_and_eqOn_of_solution isOpen_univ
    (contDiffOn_puncturedHorizontalField Set.univ) isOpen_univ ordConnected_univ (mem_univ 0)
    hγ0 hγ_sol).2 (mem_univ t)).symm

private lemma tendsto_localFlow_puncturedHorizontalField_neg_unit_atTop :
    Tendsto
      (fun t : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField t
        (WithLp.toLp 2 ![-1, (0 : ℝ)]))
      atTop (𝓝 0) := by
  let p_minus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
  have hp_ne : p_minus ≠ 0 := by
    intro h0
    have hcoord : p_minus 0 = 0 := by rw [h0]; simp
    norm_num [p_minus] at hcoord
  let f : ℝ → ℝ := fun t ↦ ODE.localFlow Set.univ puncturedHorizontalField t p_minus 0
  have hf0 : f 0 = -1 := by simp [f, p_minus]
  have hf_mono : Monotone f := monotone_localFlow_puncturedHorizontalField_zero p_minus
  have hf_lt_zero : ∀ t : ℝ, f t < 0 := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have hle : f t ≤ f 0 := hf_mono ht
      linarith
    · by_contra hge
      push Not at hge
      have hcont : ContinuousOn f (Icc 0 t) := fun s _ ↦
        (hasDerivAt_localFlow_puncturedHorizontalField_coord p_minus 0 s).continuousAt
          |>.continuousWithinAt
      obtain ⟨s₀, -, hfs₀⟩ := intermediate_value_Icc ht.le hcont ⟨by linarith, hge⟩
      have h1 : ODE.localFlow Set.univ puncturedHorizontalField s₀ p_minus 1 = 0 := by
        rw [localFlow_puncturedHorizontalField_apply_one]
        simp [p_minus]
      have heq0 : ODE.localFlow Set.univ puncturedHorizontalField s₀ p_minus = 0 := by
        rw [eq_toLp_fin2 (ODE.localFlow Set.univ puncturedHorizontalField s₀ p_minus)]
        change WithLp.toLp 2 ![f s₀,
          ODE.localFlow Set.univ puncturedHorizontalField s₀ p_minus 1] = 0
        rw [hfs₀, h1, toLp_zero_zero]
      exact localFlow_puncturedHorizontalField_ne_zero hp_ne s₀ heq0
  have hbdd : BddAbove (range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hf_lt_zero t).le
  have htend_sup : Tendsto f atTop (𝓝 (⨆ t, f t)) := tendsto_atTop_ciSup hf_mono hbdd
  let L : ℝ := ⨆ t, f t
  have hL_le : L ≤ 0 := ciSup_le fun t ↦ (hf_lt_zero t).le
  have hL_eq : L = 0 := by
    by_contra hne
    have hL_neg : L < 0 := lt_of_le_of_ne hL_le hne
    let r : ℝ := -L
    have hr : 0 < r := neg_pos.mpr hL_neg
    let c : ℝ := r ^ 2 / (1 + r ^ 2)
    have hc : 0 < c := by positivity
    let T : ℝ := 2 / c
    have hT : 0 ≤ T := by positivity
    have hstay : ∀ s ∈ Icc 0 T,
        r ≤ |ODE.localFlow Set.univ puncturedHorizontalField s p_minus 0| := by
      intro s _
      have hfs_le : f s ≤ L := le_ciSup hbdd s
      have hge_r : r ≤ -f s := by dsimp only [r]; linarith
      exact hge_r.trans (neg_le_abs _)
    have hadv := localFlow_puncturedHorizontalField_zero_add_bound hr.le hT hstay
    change p_minus 0 + c * T ≤ f T at hadv
    have hp0 : p_minus 0 = -1 := by simp [p_minus]
    have hcT : c * T = 2 := by
      dsimp only [T]
      field_simp [hc.ne']
    have hfT_lt : f T < 0 := hf_lt_zero T
    linarith
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    change Tendsto f atTop (𝓝 L) at htend_sup
    rwa [hL_eq] at htend_sup
  have hg_zero : Tendsto
      (fun t : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField t p_minus 1) atTop (𝓝 0) := by
    have hconst : (fun t : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField t p_minus 1) =
        fun _ ↦ (0 : ℝ) := by
      funext t
      rw [localFlow_puncturedHorizontalField_apply_one]
      simp [p_minus]
    rw [hconst]
    exact tendsto_const_nhds
  have hlim := tendsto_toLp_fin2 hf_zero hg_zero
  rw [toLp_zero_zero] at hlim
  exact hlim.congr fun t ↦ (eq_toLp_fin2 _).symm

private lemma tendsto_localFlow_puncturedHorizontalField_pos_unit_atTop :
    Tendsto
      (fun t : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField (-t)
        (WithLp.toLp 2 ![1, (0 : ℝ)]))
      atTop (𝓝 0) := by
  have hneg_eq : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
      -WithLp.toLp 2 ![-1, (0 : ℝ)] := by
    ext i
    fin_cases i <;> norm_num
  have hsymm : (fun t : ℝ ↦ ODE.localFlow Set.univ puncturedHorizontalField (-t)
      (WithLp.toLp 2 ![1, (0 : ℝ)])) =
      fun t : ℝ ↦ -ODE.localFlow Set.univ puncturedHorizontalField t
        (WithLp.toLp 2 ![-1, (0 : ℝ)]) := by
    funext t
    rw [hneg_eq, localFlow_puncturedHorizontalField_neg_symm, neg_neg]
  rw [hsymm]
  simpa using tendsto_localFlow_puncturedHorizontalField_neg_unit_atTop.neg

/-- For every complete $C^l$-Lyapunov function $\tau : \mathbb{R}^2 \to \mathbb{R}$ ($1 \le l$) of
`puncturedHorizontalField`, there exists a nonzero point $p \in \mathbb{R}^2 \setminus \{0\}$ such
that $\tau(p) = \tau(0)$. -/
theorem exists_ne_zero_levelSet_eq_zero_of_isCompleteLyapunovOn {l : ℕ∞} (hl : 1 ≤ l)
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ODE.IsCompleteLyapunovOn l Set.univ puncturedHorizontalField τ) :
    ∃ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 ∧ τ p = τ 0 := by
  have hτ₁ : ODE.IsCompleteLyapunovOn 1 Set.univ puncturedHorizontalField τ := hτ.of_le hl
  have hcont : Continuous τ := (contDiffOn_univ.mp hτ₁.contDiffOn).continuous
  have hX1 : ContDiffOn ℝ 1 puncturedHorizontalField Set.univ :=
    contDiffOn_puncturedHorizontalField Set.univ
  have hc : ODE.IsCompleteOn Set.univ puncturedHorizontalField :=
    isCompleteOn_puncturedHorizontalField
  let p_minus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
  let p_plus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (0 : ℝ)]
  have hp_minus_notR : p_minus ∈ Set.univ \
      ODE.chainRecurrentSetOn Set.univ puncturedHorizontalField := by
    rw [chainRecurrentSetOn_puncturedHorizontalField, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨mem_univ _, fun h0 ↦ ?_⟩
    have hcoord : p_minus 0 = 0 := by rw [h0]; simp
    norm_num [p_minus] at hcoord
  have hp_plus_notR : p_plus ∈ Set.univ \
      ODE.chainRecurrentSetOn Set.univ puncturedHorizontalField := by
    rw [chainRecurrentSetOn_puncturedHorizontalField, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨mem_univ _, fun h0 ↦ ?_⟩
    have hcoord : p_plus 0 = 0 := by rw [h0]; simp
    norm_num [p_plus] at hcoord
  have hlt_minus : τ 0 < τ p_minus := by
    have hstep1 : τ (ODE.localFlow Set.univ puncturedHorizontalField 1 p_minus) < τ p_minus := by
      simpa using hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hp_minus_notR zero_lt_one
    have htend : Tendsto
        (fun t : ℝ ↦ τ (ODE.localFlow Set.univ puncturedHorizontalField t p_minus))
        atTop (𝓝 (τ 0)) :=
      (hcont.tendsto 0).comp tendsto_localFlow_puncturedHorizontalField_neg_unit_atTop
    have hle1 : τ 0 ≤ τ (ODE.localFlow Set.univ puncturedHorizontalField 1 p_minus) := by
      refine le_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact le_rfl
      · exact (hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hp_minus_notR hlt).le
    exact hle1.trans_lt hstep1
  have hlt_plus : τ p_plus < τ 0 := by
    have hstep1 : τ p_plus <
        τ (ODE.localFlow Set.univ puncturedHorizontalField (-1) p_plus) := by
      simpa using hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hp_plus_notR
        (by norm_num : (-1 : ℝ) < 0)
    have htend : Tendsto
        (fun t : ℝ ↦ τ (ODE.localFlow Set.univ puncturedHorizontalField (-t) p_plus))
        atTop (𝓝 (τ 0)) :=
      (hcont.tendsto 0).comp tendsto_localFlow_puncturedHorizontalField_pos_unit_atTop
    have hge1 : τ (ODE.localFlow Set.univ puncturedHorizontalField (-1) p_plus) ≤ τ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact le_rfl
      · exact (hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hp_plus_notR (neg_lt_neg hlt)).le
    exact hstep1.trans_le hge1
  let arc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have harc_cont : Continuous arc := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    have hpi : Continuous (fun θ : ℝ ↦ (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)) :=
      continuous_pi (Fin.forall_fin_two.mpr ⟨Real.continuous_cos, Real.continuous_sin⟩)
    exact e.symm.continuous.comp hpi
  have harc0 : arc 0 = p_plus := by
    ext i
    fin_cases i <;> simp [arc, p_plus]
  have harc_pi : arc Real.pi = p_minus := by
    ext i
    fin_cases i <;> simp [arc, p_minus]
  have hmem_val : τ 0 ∈ Icc ((τ ∘ arc) 0) ((τ ∘ arc) Real.pi) :=
    ⟨by rw [Function.comp_apply, harc0]; exact hlt_plus.le,
     by rw [Function.comp_apply, harc_pi]; exact hlt_minus.le⟩
  obtain ⟨θ₀, -, hθ₀⟩ :=
    intermediate_value_Icc Real.pi_pos.le (hcont.comp harc_cont).continuousOn hmem_val
  refine ⟨arc θ₀, ?_, hθ₀⟩
  intro h0
  have hc0 : (arc θ₀) 0 = 0 := by rw [h0]; simp
  have hs0 : (arc θ₀) 1 = 0 := by rw [h0]; simp
  have hcs : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 0 := by
    have hcos : Real.cos θ₀ = 0 := hc0
    have hsin : Real.sin θ₀ = 0 := hs0
    rw [hcos, hsin]
    norm_num
  linarith [Real.cos_sq_add_sin_sq θ₀]

/-- For every complete $C^l$-Lyapunov function $\tau$ ($1 \le l$) of `puncturedHorizontalField`,
the chain-recurrent set $\mathcal{R}_X = \{0\}$ is a strict subset of the critical level set
$\{p \in \mathbb{R}^2 \mid \tau(p) = \tau(0)\}$. -/
theorem chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField {l : ℕ∞} (hl : 1 ≤ l)
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ODE.IsCompleteLyapunovOn l Set.univ puncturedHorizontalField τ) :
    ODE.chainRecurrentSetOn Set.univ puncturedHorizontalField ⊂ {p | τ p = τ 0} := by
  rw [chainRecurrentSetOn_puncturedHorizontalField, ssubset_iff_subset_ne]
  refine ⟨singleton_subset_iff.mpr rfl, ?_⟩
  obtain ⟨p, hp_ne, hp_eq⟩ := exists_ne_zero_levelSet_eq_zero_of_isCompleteLyapunovOn hl hτ
  intro heq
  have hp_mem : p ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [heq]
    exact hp_eq
  exact hp_ne (mem_singleton_iff.mp hp_mem)

end CriticalLevelContainment

/-! ### 2. Optimality of $C^l$ regularity (`horizontalShearField`) -/

section RegularityOptimality

/-- Horizontal shear vector field $X(x, y) = \chi(y) e_0$ on $\mathbb{R}^2$ associated with a
profile $\chi : \mathbb{R} \to \mathbb{R}$. -/
def horizontalShearField (χ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  χ (p 1) • EuclideanSpace.single 0 1

/-- Definitional expansion of `horizontalShearField`. -/
lemma horizontalShearField_def (χ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    horizontalShearField χ p = χ (p 1) • EuclideanSpace.single 0 1 := by rfl

/-- First coordinate of `horizontalShearField`. -/
@[simp, grind =]
lemma horizontalShearField_apply_zero (χ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    horizontalShearField χ p 0 = χ (p 1) := by
  simp [horizontalShearField]

/-- Second coordinate of `horizontalShearField`. -/
@[simp, grind =]
lemma horizontalShearField_apply_one (χ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    horizontalShearField χ p 1 = 0 := by
  simp [horizontalShearField]

/-- $C^m$ regularity of `horizontalShearField χ` on $\mathbb{R}^2$ when $\chi$ is $C^m$. -/
theorem contDiff_horizontalShearField {m : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ m χ) :
    ContDiff ℝ m (horizontalShearField χ) := by
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (hχ.comp proj₁.contDiff).smul contDiff_const

/-- `horizontalShearField χ` is $C^m$ on every subset $U \subseteq \mathbb{R}^2$ when $\chi$ is
$C^m$. -/
theorem contDiffOn_horizontalShearField {m : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ m χ)
    (U : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ m (horizontalShearField χ) U :=
  (contDiff_horizontalShearField hχ).contDiffOn

private lemma hasDerivAt_horizontalShear_curve (χ : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (WithLp.toLp 2 ![p 0 + s * χ (p 1), p 1] : EuclideanSpace ℝ (Fin 2)))
      (horizontalShearField χ (WithLp.toLp 2 ![p 0 + t * χ (p 1), p 1])) t := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ p 0 + s * χ (p 1)) (χ (p 1)) t :=
    (((hasDerivAt_id' t).mul_const (χ (p 1))).const_add (p 0)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun _ : ℝ ↦ p 1) 0 t := hasDerivAt_const t (p 1)
  have htot := hasDerivAt_toLp_fin2 hd0 hd1
  have hfield : (WithLp.toLp 2 ![χ (p 1), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
      horizontalShearField χ (WithLp.toLp 2 ![p 0 + t * χ (p 1), p 1]) := by
    ext i
    fin_cases i <;> simp
  rwa [hfield] at htot

/-- Global completeness of `horizontalShearField χ` on $\mathbb{R}^2$ when $\chi$ is $C^l$ with
$1 \le l$. -/
theorem isCompleteOn_horizontalShearField {l : ℕ∞} (hl : 1 ≤ l) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ l χ) :
    ODE.IsCompleteOn Set.univ (horizontalShearField χ) := by
  have hX1 : ContDiffOn ℝ 1 (horizontalShearField χ) Set.univ :=
    (contDiffOn_horizontalShearField hχ Set.univ).of_le (by exact_mod_cast hl)
  refine ODE.isCompleteOn_of_forall_exists_solution isOpen_univ hX1 fun p _ ↦ ?_
  refine ⟨fun t ↦ WithLp.toLp 2 ![p 0 + t * χ (p 1), p 1], ?_,
    fun t ↦ ⟨mem_univ _, hasDerivAt_horizontalShear_curve χ p t⟩⟩
  simpa using (eq_toLp_fin2 p).symm

/-- Explicit global flow $\Phi_t(x, y) = (x + t \chi(y), y)$ of `horizontalShearField χ` on
$\mathbb{R}^2$. -/
theorem localFlow_horizontalShearField {l : ℕ∞} (hl : 1 ≤ l) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ l χ) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ODE.localFlow Set.univ (horizontalShearField χ) t p =
      WithLp.toLp 2 ![p 0 + t * χ (p 1), p 1] := by
  have hX1 : ContDiffOn ℝ 1 (horizontalShearField χ) Set.univ :=
    (contDiffOn_horizontalShearField hχ Set.univ).of_le (by exact_mod_cast hl)
  have h0 : (WithLp.toLp 2 ![p 0 + (0 : ℝ) * χ (p 1), p 1] : EuclideanSpace ℝ (Fin 2)) = p := by
    simpa using (eq_toLp_fin2 p).symm
  exact ((ODE.subset_localFlowDomain_and_eqOn_of_solution isOpen_univ hX1 isOpen_univ
    ordConnected_univ (mem_univ 0) h0
    (fun s _ ↦ ⟨mem_univ _, hasDerivAt_horizontalShear_curve χ p s⟩)).2 (mem_univ t)).symm

/-- When $\chi : \mathbb{R} \to (0, \infty)$ is $C^l$ ($1 \le l$) and strictly positive, the
continuous-gauge chain-recurrent set of `horizontalShearField χ` on $\mathbb{R}^2$ is empty. -/
theorem chainRecurrentSetOn_horizontalShearField_eq_empty {l : ℕ∞} (hl : 1 ≤ l) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ l χ) (hpos : ∀ y, 0 < χ y) :
    ODE.chainRecurrentSetOn Set.univ (horizontalShearField χ) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  rw [ODE.mem_chainRecurrentSetOn_iff, ODE.isChainRecurrentOn_iff] at hp
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let ε : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ χ (z 1) / 2
  have hε_cont : ContinuousOn ε Set.univ :=
    ((hχ.continuous.comp proj₁.continuous).div_const 2).continuousOn
  have hε_pos : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), 0 < ε z :=
    fun z _ ↦ half_pos (hpos (z 1))
  obtain ⟨m, pts, times, hch, h0, hm⟩ := hp.2 1 one_pos ε hε_cont hε_pos
  have hstep : ∀ i < m, pts i 0 + χ (pts i 1) / 2 ≤ pts (i + 1) 0 := by
    intro i hi
    have hti : 1 ≤ times i := hch.le_time hi
    have hd := hch.dist_le hi
    rw [localFlow_horizontalShearField hl hχ] at hd
    have hpi : |(pts i 0 + times i * χ (pts i 1)) - pts (i + 1) 0| ≤
        dist (WithLp.toLp 2 ![pts i 0 + times i * χ (pts i 1), pts i 1]) (pts (i + 1)) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        ((WithLp.toLp 2 ![pts i 0 + times i * χ (pts i 1), pts i 1] :
          EuclideanSpace ℝ (Fin 2)) - pts (i + 1)) 0
    have hle_ε : (pts i 0 + times i * χ (pts i 1)) - pts (i + 1) 0 ≤ χ (pts i 1) / 2 :=
      (le_abs_self _).trans (hpi.trans hd)
    have hpos_i : 0 < χ (pts i 1) := hpos (pts i 1)
    nlinarith
  have hind : ∀ k, 1 ≤ k → k ≤ m → p 0 + χ (p 1) / 2 ≤ pts k 0 := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      have hk_lt : k < m := hkm
      have hst := hstep k hk_lt
      by_cases hk0 : k = 0
      · subst hk0
        rwa [h0] at hst
      · have hprev := ih (Nat.pos_of_ne_zero hk0) hk_lt.le
        have hpos_k : 0 < χ (pts k 1) := hpos (pts k 1)
        linarith
  have hfin := hind m hch.one_le le_rfl
  rw [hm] at hfin
  linarith [hpos (p 1)]

/-- Trajectory shift identity along `horizontalShearField χ`: if $\tau_K$ is differentiable on an
open set $V \subseteq \mathbb{R}^2$ on which $\dot{\tau}_K = -1$ and the horizontal flow segment
$\{(x + s \chi(y), y) \mid s \in [0, t]\}$ lies in $V$, then
$\tau_K(x + t \chi(y), y) - \tau_K(x, y) = -t$. -/
theorem apply_horizontalShear_shift_sub_eq_neg {l : ℕ∞} (hl : 1 ≤ l) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ l χ) {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {τ_K : EuclideanSpace ℝ (Fin 2) → ℝ} (hτ_diff : DifferentiableOn ℝ τ_K V)
    (horb : ∀ p ∈ V, Dynamics.orbitalDeriv (horizontalShearField χ) τ_K p = -1)
    {x y t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ s ∈ Icc 0 t,
      (WithLp.toLp 2 ![x + s * χ y, y] : EuclideanSpace ℝ (Fin 2)) ∈ V) :
    τ_K (WithLp.toLp 2 ![x + t * χ y, y]) - τ_K (WithLp.toLp 2 ![x, y]) = -t := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have hX1 : ContDiffOn ℝ 1 (horizontalShearField χ) Set.univ :=
    (contDiffOn_horizontalShearField hχ Set.univ).of_le (by exact_mod_cast hl)
  have hc := isCompleteOn_horizontalShearField hl hχ
  let φ : ℝ → ℝ := fun s ↦ τ_K (ODE.localFlow Set.univ (horizontalShearField χ) s p) + s
  have hderiv : ∀ s ∈ Icc 0 t, HasDerivAt φ 0 s := by
    intro s hs
    have hfl_eq : ODE.localFlow Set.univ (horizontalShearField χ) s p =
        WithLp.toLp 2 ![x + s * χ y, y] := localFlow_horizontalShearField hl hχ s p
    have hmem_V : ODE.localFlow Set.univ (horizontalShearField χ) s p ∈ V := by
      rw [hfl_eq]
      exact hseg s hs
    have hdiff_at : DifferentiableAt ℝ τ_K (ODE.localFlow Set.univ (horizontalShearField χ) s p) :=
      hτ_diff.differentiableAt (hV.mem_nhds hmem_V)
    have hd_comp := hdiff_at.hasFDerivAt.comp_hasDerivAt s
      (hc.hasDerivAt_localFlow isOpen_univ hX1 s (mem_univ p))
    rw [← Dynamics.orbitalDeriv_def, horb _ hmem_V] at hd_comp
    exact (hd_comp.add (hasDerivAt_id s)).congr_deriv (by ring)
  have hmono1 : MonotoneOn φ (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hderiv s (interior_subset hs)).deriv])
  have hmono2 : AntitoneOn φ (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hderiv s (interior_subset hs)).deriv])
  have heq : φ t = φ 0 := le_antisymm
    (hmono2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
    (hmono1 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  dsimp only [φ] at heq
  rw [localFlow_horizontalShearField hl hχ t p, ODE.localFlow_zero] at heq
  change τ_K (WithLp.toLp 2 ![x + t * χ y, y]) + t = τ_K (WithLp.toLp 2 ![x, y]) + 0 at heq
  linarith

private lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · ext; simp [inv_mul_cancel₀ hL]
  · ext; simp [inv_mul_cancel₀ hL]

/-- Optimality of $C^l$ regularity for complete Lyapunov functions with prescribed orbital
derivative: let $l \ge 1$ and let $\chi : \mathbb{R} \to (0, \infty)$ be $C^l$. Suppose
$\tau_K : \mathbb{R}^2 \to \mathbb{R}$ satisfies $\dot{\tau}_K = -1$ along `horizontalShearField χ`
on the unit square $K = [0, 1] \times [0, 1]$ and is $C^{l+1}$ on a nonempty open subset
$V \subseteq K$. Then there exists a nonempty open interval $(a, b)$ ($a < b$) on which $\chi$ is
$C^{l+1}$. -/
theorem contDiffOn_shear_profile_of_prescribed_lyapunov {l : ℕ} (hl : 1 ≤ l)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ l χ) (hχ_pos : ∀ y, 0 < χ y)
    {τ_K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (horb : ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1},
      Dynamics.orbitalDeriv (horizontalShearField χ) τ_K p = -1)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hVK : V ⊆ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1})
    (hτ_V : ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) τ_K V) :
    ∃ a b : ℝ, a < b ∧ ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) χ (Ioo a b) := by
  have hl_enat : (1 : ℕ∞) ≤ (l : ℕ∞) := by exact_mod_cast hl
  have hl1_ne : (((l + 1 : ℕ) : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hτ_diff : DifferentiableOn ℝ τ_K V :=
    (hτ_V.of_le (by exact_mod_cast Nat.le_add_left 1 l)).differentiableOn one_ne_zero
  have horb_V : ∀ p ∈ V, Dynamics.orbitalDeriv (horizontalShearField χ) τ_K p = -1 :=
    fun p hp ↦ horb p (hVK hp)
  obtain ⟨p₀, hp₀V⟩ := hV_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hV_open p₀ hp₀V
  let x₀ : ℝ := p₀ 0
  let y₀ : ℝ := p₀ 1
  have hp₀_eq : WithLp.toLp 2 ![x₀, y₀] = p₀ := (eq_toLp_fin2 p₀).symm
  have hχ₀_pos : 0 < χ y₀ := hχ_pos y₀
  let t₀ : ℝ := r / (4 * χ y₀)
  have ht₀_pos : 0 < t₀ := div_pos hr_pos (by positivity)
  have ht₀_mul : t₀ * χ y₀ = r / 4 := by
    dsimp only [t₀]
    field_simp [hχ₀_pos.ne']
  let x₁ : ℝ := x₀ + t₀ * χ y₀
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, y₀]
  have dist_toLp_le : ∀ u v : ℝ,
      dist (WithLp.toLp 2 ![u, v]) p₀ ≤ |u - x₀| + |v - y₀| := by
    intro u v
    have hsplit : (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2)) - p₀ =
        (u - x₀) • EuclideanSpace.single 0 1 + (v - y₀) • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [x₀, y₀]
    rw [dist_eq_norm, hsplit]
    calc ‖(u - x₀) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
            (v - y₀) • EuclideanSpace.single 1 1‖
        ≤ ‖(u - x₀) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ +
            ‖(v - y₀) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))‖ :=
          norm_add_le _ _
      _ = |u - x₀| + |v - y₀| := by
          simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs]
  have hp₁V : p₁ ∈ V := by
    apply hball
    rw [Metric.mem_ball]
    have hd := dist_toLp_le x₁ y₀
    have hsub : x₁ - x₀ = r / 4 := by dsimp only [x₁]; linarith
    rw [hsub, sub_self, abs_zero, add_zero, abs_of_pos (by positivity)] at hd
    linarith
  let swapMap : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.2, q.1]
  have hswap_cd : ContDiff ℝ ((l + 1 : ℕ) : ℕ∞) swapMap := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    have hpi : ContDiff ℝ ((l + 1 : ℕ) : ℕ∞) (fun q : ℝ × ℝ ↦ (![q.2, q.1] : Fin 2 → ℝ)) :=
      contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨contDiff_snd, contDiff_fst⟩)
    exact e.symm.contDiff.comp hpi
  let F : ℝ × ℝ → ℝ := τ_K ∘ swapMap
  have hF_inv : ∀ x : ℝ, swapMap (y₀, x) ∈ V →
      ContDiffAt ℝ ((l + 1 : ℕ) : ℕ∞) F (y₀, x) ∧
        (fderiv ℝ F (y₀, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    intro x hxV
    have hcdF : ContDiffAt ℝ ((l + 1 : ℕ) : ℕ∞) F (y₀, x) :=
      (hτ_V.contDiffAt (hV_open.mem_nhds hxV)).comp (y₀, x) hswap_cd.contDiffAt
    refine ⟨hcdF, isInvertible_of_apply_one_ne_zero ?_⟩
    let L : ℝ →L[ℝ] ℝ := fderiv ℝ F (y₀, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
    have hinr : HasFDerivAt (fun u : ℝ ↦ (y₀, u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) x := by
      have hadd := (hasFDerivAt_const (y₀, (0 : ℝ)) x).add
        (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
      rw [zero_add] at hadd
      exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp)
    have hd_F : HasDerivAt (fun u : ℝ ↦ F (y₀, u)) (L 1) x :=
      ((hcdF.differentiableAt hl1_ne).hasFDerivAt.comp x hinr).hasDerivAt
    have hd_shift : HasDerivAt (fun s : ℝ ↦ F (y₀, x + s * χ y₀)) (L 1 * χ y₀) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ x + s * χ y₀) (χ y₀) 0 :=
        (((hasDerivAt_id' 0).mul_const (χ y₀)).const_add x).congr_deriv (by ring)
      have hx0 : x + (0 : ℝ) * χ y₀ = x := by ring
      rw [← hx0] at hd_F
      exact hd_F.comp 0 hlin
    have hdiff_qx : DifferentiableAt ℝ τ_K (swapMap (y₀, x)) :=
      hτ_diff.differentiableAt (hV_open.mem_nhds hxV)
    have hd_orb : HasDerivAt
        (fun s : ℝ ↦ τ_K (WithLp.toLp 2 ![x + s * χ y₀, y₀])) (-1) 0 := by
      have hcurv := hasDerivAt_horizontalShear_curve χ (swapMap (y₀, x)) 0
      have h0_eq : (WithLp.toLp 2 ![x + (0 : ℝ) * χ y₀, y₀] : EuclideanSpace ℝ (Fin 2)) =
          swapMap (y₀, x) := by
        ext i
        fin_cases i <;> simp [swapMap]
      have hcurv' : HasDerivAt
          (fun s : ℝ ↦ (WithLp.toLp 2 ![x + s * χ y₀, y₀] : EuclideanSpace ℝ (Fin 2)))
          (horizontalShearField χ (swapMap (y₀, x))) 0 := by
        simpa only [swapMap, Matrix.cons_val_zero, Matrix.cons_val_one, h0_eq] using hcurv
      have hf_at : HasFDerivAt τ_K (fderiv ℝ τ_K (swapMap (y₀, x)))
          (WithLp.toLp 2 ![x + (0 : ℝ) * χ y₀, y₀]) := by
        rw [h0_eq]
        exact hdiff_qx.hasFDerivAt
      have hcomp := hf_at.comp_hasDerivAt 0 hcurv'
      change HasDerivAt (fun s : ℝ ↦ τ_K (WithLp.toLp 2 ![x + s * χ y₀, y₀]))
        (fderiv ℝ τ_K (swapMap (y₀, x)) (horizontalShearField χ (swapMap (y₀, x)))) 0 at hcomp
      rw [← Dynamics.orbitalDeriv_def, horb_V _ hxV] at hcomp
      exact hcomp
    have hprod_eq : L 1 * χ y₀ = -1 := hd_shift.unique hd_orb
    intro hL0
    rw [hL0, zero_mul] at hprod_eq
    norm_num at hprod_eq
  have hswap0 : swapMap (y₀, x₀) ∈ V := by
    dsimp only [swapMap]
    rwa [hp₀_eq]
  obtain ⟨hcd0, hinv0⟩ := hF_inv x₀ hswap0
  obtain ⟨hcd1, hinv1⟩ := hF_inv x₁ hp₁V
  let φ₀ : ℝ → ℝ := hcd0.implicitFunction hl1_ne hinv0
  let φ₁ : ℝ → ℝ := hcd1.implicitFunction hl1_ne hinv1
  have hφ₀_self : φ₀ y₀ = x₀ := hcd0.implicitFunction_apply_self hl1_ne hinv0
  have hφ₀_cd : ContDiffAt ℝ ((l + 1 : ℕ) : ℕ∞) φ₀ y₀ :=
    hcd0.contDiffAt_implicitFunction hl1_ne hinv0
  have hφ₁_cd : ContDiffAt ℝ ((l + 1 : ℕ) : ℕ∞) φ₁ y₀ :=
    hcd1.contDiffAt_implicitFunction hl1_ne hinv1
  have hseg0 : ∀ s ∈ Icc 0 t₀,
      (WithLp.toLp 2 ![x₀ + s * χ y₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ V := by
    intro s hs
    apply hball
    rw [Metric.mem_ball]
    have hd := dist_toLp_le (x₀ + s * χ y₀) y₀
    have hsub : x₀ + s * χ y₀ - x₀ = s * χ y₀ := by ring
    rw [hsub, sub_self, abs_zero, add_zero,
      abs_of_nonneg (mul_nonneg hs.1 hχ₀_pos.le)] at hd
    have hle : s * χ y₀ ≤ r / 4 := by
      have := mul_le_mul_of_nonneg_right hs.2 hχ₀_pos.le
      linarith
    linarith
  have hF1_eq : F (y₀, x₁) = F (y₀, x₀) - t₀ := by
    have hshift0 := apply_horizontalShear_shift_sub_eq_neg hl_enat hχ hV_open hτ_diff horb_V
      ht₀_pos.le hseg0
    dsimp only [F, Function.comp_apply, swapMap, x₁]
    linarith
  let cand : ℝ → ℝ := fun y ↦ φ₀ y + t₀ * χ y
  have hcand_cont : ContinuousAt cand y₀ :=
    (hφ₀_cd.continuousAt).add (continuousAt_const.mul hχ.continuous.continuousAt)
  have hcand_y₀ : cand y₀ = x₁ := by
    dsimp only [cand, x₁]
    rw [hφ₀_self]
  have hpair_tend : Tendsto (fun y : ℝ ↦ (y, cand y)) (𝓝 y₀) (𝓝 (y₀, x₁)) := by
    rw [← hcand_y₀]
    exact continuousAt_id.prodMk hcand_cont
  have hev_iff : ∀ᶠ y in 𝓝 y₀, F (y, cand y) = F (y₀, x₁) ↔ φ₁ y = cand y :=
    hpair_tend.eventually (hcd1.eventually_apply_eq_iff_implicitFunction hl1_ne hinv1)
  have hev_seg : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ Icc 0 t₀,
      (WithLp.toLp 2 ![φ₀ y + s * χ y, y] : EuclideanSpace ℝ (Fin 2)) ∈ V := by
    have hφ₀_near : ∀ᶠ y in 𝓝 y₀, |φ₀ y - x₀| < r / 4 := by
      have htend := hφ₀_cd.continuousAt.tendsto
      rw [hφ₀_self] at htend
      exact (Metric.tendsto_nhds.mp htend (r / 4) (by positivity)).mono fun y hy ↦ by
        rwa [Real.dist_eq] at hy
    have hχ_near : ∀ᶠ y in 𝓝 y₀, t₀ * χ y < r / 2 := by
      have htend : Tendsto (fun y ↦ t₀ * χ y) (𝓝 y₀) (𝓝 (r / 4)) := by
        rw [← ht₀_mul]
        exact continuousAt_const.mul hχ.continuous.continuousAt
      exact htend.eventually (gt_mem_nhds (by linarith))
    have hy_near : ∀ᶠ y in 𝓝 y₀, |y - y₀| < r / 4 :=
      Filter.mem_of_superset (Metric.ball_mem_nhds y₀ (by positivity : 0 < r / 4)) fun y hy ↦ by
        rwa [Metric.mem_ball, Real.dist_eq] at hy
    filter_upwards [hφ₀_near, hχ_near, hy_near] with y h1 h2 h3 s hs
    apply hball
    rw [Metric.mem_ball]
    have hd := dist_toLp_le (φ₀ y + s * χ y) y
    have htri : |φ₀ y + s * χ y - x₀| ≤ |φ₀ y - x₀| + |s * χ y| := by
      have heq_sub : φ₀ y + s * χ y - x₀ = (φ₀ y - x₀) + s * χ y := by ring
      rw [heq_sub]
      exact abs_add_le _ _
    have hs_pos : 0 ≤ s * χ y := mul_nonneg hs.1 (hχ_pos y).le
    rw [abs_of_nonneg hs_pos] at htri
    have hs_le : s * χ y ≤ t₀ * χ y := mul_le_mul_of_nonneg_right hs.2 (hχ_pos y).le
    linarith
  have hev_χ : χ =ᶠ[𝓝 y₀] fun y ↦ t₀⁻¹ * (φ₁ y - φ₀ y) := by
    filter_upwards [hcd0.eventually_apply_implicitFunction hl1_ne hinv0, hev_iff, hev_seg]
      with y hF0 hiff hseg_y
    have hshift_y := apply_horizontalShear_shift_sub_eq_neg hl_enat hχ hV_open hτ_diff horb_V
      ht₀_pos.le hseg_y
    have hF_cand : F (y, cand y) = F (y₀, x₁) := by
      have hF0' : F (y, φ₀ y) = F (y₀, x₀) := hF0
      have hshift_F : F (y, cand y) - F (y, φ₀ y) = -t₀ := hshift_y
      linarith
    have hφ₁_eq : φ₁ y = φ₀ y + t₀ * χ y := hiff.mp hF_cand
    rw [hφ₁_eq]
    field_simp [ht₀_pos.ne']
    ring
  have hχ_cd_at : ContDiffAt ℝ ((l + 1 : ℕ) : ℕ∞) χ y₀ :=
    (contDiffAt_const.mul (hφ₁_cd.sub hφ₀_cd)).congr_of_eventuallyEq hev_χ
  obtain ⟨U_y, hUy_open, hy₀_mem, hcd_on⟩ :=
    (hχ_cd_at.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  have huniv_inter : insert y₀ (Set.univ : Set ℝ) ∩ U_y = U_y := by simp
  rw [huniv_inter] at hcd_on
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUy_open y₀ hy₀_mem
  rw [Real.ball_eq_Ioo] at hε_sub
  exact ⟨y₀ - ε, y₀ + ε, by linarith, hcd_on.mono hε_sub⟩

/-- Contrapositive optimality corollary: if $\chi : \mathbb{R} \to (0, \infty)$ is $C^l$ ($1 \le l$)
and is nowhere $C^{l+1}$ on any nonempty open interval $(a, b)$, then no function
$\tau_K : \mathbb{R}^2 \to \mathbb{R}$ satisfying $\dot{\tau}_K = -1$ on
$K = [0, 1] \times [0, 1]$ can be $C^{l+1}$ on any nonempty open subset $V \subseteq K$. -/
theorem not_contDiffOn_succ_of_nowhere_contDiffOn_succ {l : ℕ} (hl : 1 ≤ l)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ l χ) (hχ_pos : ∀ y, 0 < χ y)
    (hnowhere : ∀ a b : ℝ, a < b → ¬ ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) χ (Ioo a b))
    {τ_K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (horb : ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1},
      Dynamics.orbitalDeriv (horizontalShearField χ) τ_K p = -1)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hVK : V ⊆ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1}) :
    ¬ ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) τ_K V := by
  intro hτ_V
  obtain ⟨a, b, hab, hcd⟩ := contDiffOn_shear_profile_of_prescribed_lyapunov hl hχ hχ_pos horb
    hV_open hV_ne hVK hτ_V
  exact hnowhere a b hab hcd

end RegularityOptimality

/-! ### 3. Completeness sharpness: planar dipole counterexample -/

section CompletenessSharpness

/-- Completeness sharpness for prescribed orbital derivatives: on $U = \mathbb{R}^2$, the smooth
incomplete vector field `ODE.planarDipoleField` satisfies every literal hypothesis of the
un-repaired prescribed-orbital-derivative theorem on $K = \{(-1, 0)\} \subseteq U \setminus
\mathcal{R}_X$ with $g \equiv -1$, yet admits no $C^1$ function $\tau_K$ with $\dot{\tau}_K \le 0$
on $U$ and $\dot{\tau}_K|_K = g$, and hence no complete $C^l$-Lyapunov function ($1 \le l$) with
prescribed orbital derivative $g$ on $K$. -/
theorem not_exists_prescribed_lyapunov_planarDipole :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ODE.planarDipoleField
    let p_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (0 : ℝ)]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {p_neg}
    let U_K : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1
    IsOpen U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) X U ∧
      IsCompact K ∧
      K ⊆ U \ ODE.chainRecurrentSetOn U X ∧
      IsOpen U_K ∧
      K ⊆ U_K ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g U_K ∧
      (∀ x ∈ U_K, g x < 0) ∧
      (¬ ∃ τ_K : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ 1 τ_K U ∧
          (∀ p ∈ U, Dynamics.orbitalDeriv X τ_K p ≤ 0) ∧
          EqOn (Dynamics.orbitalDeriv X τ_K) g K) ∧
      (¬ ∃ τ_K : EuclideanSpace ℝ (Fin 2) → ℝ,
        ODE.IsCompleteLyapunovOn ⊤ U X τ_K ∧
          EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
          ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0) ∧
      (∀ l : ℕ∞, 1 ≤ l →
        ¬ ∃ τ_K : EuclideanSpace ℝ (Fin 2) → ℝ,
          ODE.IsCompleteLyapunovOn l U X τ_K ∧
            EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
            ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0) := by
  intro U X p_neg K U_K g
  have hno_sub : ¬ ∃ τ_K : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 1 τ_K U ∧
        (∀ p ∈ U, Dynamics.orbitalDeriv X τ_K p ≤ 0) ∧
        EqOn (Dynamics.orbitalDeriv X τ_K) g K := by
    rintro ⟨τ_K, hcd, hnonpos, heqK⟩
    have h0 := ODE.orbitalDeriv_eq_zero_of_orbitalDeriv_planarDipoleField_nonpos hcd
      (fun p ↦ hnonpos p (mem_univ p)) p_neg
    have hm1 : Dynamics.orbitalDeriv X τ_K p_neg = -1 := heqK (mem_singleton p_neg)
    rw [h0] at hm1
    norm_num at hm1
  have hno_all : ∀ l : ℕ∞, 1 ≤ l →
      ¬ ∃ τ_K : EuclideanSpace ℝ (Fin 2) → ℝ,
        ODE.IsCompleteLyapunovOn l U X τ_K ∧
          EqOn (Dynamics.orbitalDeriv X τ_K) g K ∧
          ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ_K p < 0 := by
    rintro l hl ⟨τ_K, hcomp, heqK, -⟩
    have hτ₁ : ODE.IsCompleteLyapunovOn 1 U X τ_K := hcomp.of_le hl
    exact hno_sub ⟨τ_K, hτ₁.contDiffOn, fun p hp ↦ hτ₁.isLyapunovOn.orbitalDeriv_nonpos hp, heqK⟩
  exact ⟨isOpen_univ, ODE.contDiffOn_planarDipoleField Set.univ, isCompact_singleton,
    singleton_subset_iff.mpr ⟨mem_univ _, ODE.notMem_chainRecurrentSetOn_planarDipoleField⟩,
    isOpen_univ, subset_univ _, contDiffOn_const, fun _ _ ↦ by norm_num,
    hno_sub, hno_all ⊤ le_top, hno_all⟩

end CompletenessSharpness

/-! ### 4. Critical-set sharpness: cubic-inflection counterexample -/

section CriticalSetSharpness

private lemma hasGradientAt_cubicInflection (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0 - 100) ^ 3)
      ((-3 * (x 0 - 100) ^ 2) • EuclideanSpace.single 0 1) x := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      ⇑(toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) := by
    funext y
    rw [toDual_apply_apply]
    have hy : y = y 0 • e₀ := by
      ext i
      fin_cases i
      simp [e₀]
    conv_rhs => rw [hy]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      PiLp.norm_single, norm_one, one_pow, mul_one]
  have hd_cubic : HasDerivAt (fun u : ℝ ↦ -(u - 100) ^ 3) (-3 * (x 0 - 100) ^ 2) (x 0) := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - 100) 1 (x 0) :=
      (hasDerivAt_id' (x 0)).sub_const 100
    exact (hsub.pow 3).neg.congr_deriv (by ring)
  have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(y 0 - 100) ^ 3)
      (toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((-3 * (x 0 - 100) ^ 2) • e₀)) x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) x := by
      rw [hcoord]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀).hasFDerivAt
    have hcomp := hd_cubic.comp_hasFDerivAt x hlin
    rwa [map_smul]
  exact hasGradientAt_iff_hasFDerivAt.mpr hfderiv

/-- Critical-set sharpness for flow-box modification: on $U = \mathbb{R}^1$ with the complete unit
drift $X \equiv e_0$, the cubic-inflection function $\tau(x) = -(x_0 - 100)^3$ is a complete
$C^\infty$-Lyapunov function satisfying every literal hypothesis of the flow-box modification
proposition on $K = \{0\}$ with single-section cover $V_0 = W_0 = \{0\}$ at level $s_0 = 100^3$,
yet no function $\overline{\tau}_K$ agreeing with $\tau$ outside $\mathcal{W}_{s_0, 2}$ can satisfy
$\{p \in U \mid \nabla \overline{\tau}_K(p) = 0\} = \mathcal{R}_X$. -/
theorem not_exists_modified_lyapunov_criticalSet_cubicDrift :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let X : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let τ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0 - 100) ^ 3
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let s : Fin 1 → ℝ := fun _ ↦ 100 ^ 3
    let V : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {0}
    let W : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {0}
    IsOpen U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) X U ∧
      ODE.IsCompleteOn U X ∧
      IsCompact K ∧
      K ⊆ U \ ODE.chainRecurrentSetOn U X ∧
      ODE.IsCompleteLyapunovOn ⊤ U X τ ∧
      StrictAnti s ∧
      (∀ i : Fin 1, IsLevelSection U X τ (s i) (V i) ∧
        IsLevelSection U X τ (s i) (W i) ∧
        closure (V i) ⊆ W i) ∧
      (K ⊆ ⋃ i : Fin 1, flowBox U X (V i) 1) ∧
      (∀ i : Fin 1, ∀ p ∈ closedFlowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
        Dynamics.orbitalDeriv X τ p < -(1 : ℝ) - 3) ∧
      (∀ i : Fin 1, ∀ p ∈ flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
        Dynamics.orbitalDeriv X τ p < -(1 : ℝ) - 3) ∧
      (¬ ∃ τ_bar : EuclideanSpace ℝ (Fin 1) → ℝ,
        EqOn τ_bar τ (U \ ⋃ i : Fin 1, flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)) ∧
          {p ∈ U | gradient τ_bar p = 0} = ODE.chainRecurrentSetOn U X) := by
  intro U e₀ X τ K s V W
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hcoord : e₀ 0 = 0 := by rw [h0]; simp
    simp [e₀] at hcoord
  have hc : ODE.IsCompleteOn U X := ODE.isCompleteOn_const_drift e₀
  have hR : ODE.chainRecurrentSetOn U X = ∅ :=
    ODE.chainRecurrentSetOn_const_drift_eq_empty he₀_ne
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient τ x = (-3 * (x 0 - 100) ^ 2) • e₀ :=
    fun x ↦ (hasGradientAt_cubicInflection x).gradient
  have horb : ∀ x : EuclideanSpace ℝ (Fin 1),
      Dynamics.orbitalDeriv X τ x = -3 * (x 0 - 100) ^ 2 := by
    intro x
    rw [Dynamics.orbitalDeriv_eq_inner_gradient, hgrad x, real_inner_smul_left,
      real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow, mul_one]
  have hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ U := by
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (((proj₀.contDiff.sub contDiff_const).pow 3).neg).contDiffOn
  have hτ_lyap : ODE.IsLyapunovOn ⊤ U X τ := by
    rw [ODE.isLyapunovOn_iff]
    refine ⟨hτ_cd, fun p _ ↦ ?_, fun p _ hg ↦ ?_⟩
    · rw [horb p]
      nlinarith [sq_nonneg (p 0 - 100)]
    · rw [horb p]
      have hsq_ne : (p 0 - 100) ^ 2 ≠ 0 := by
        intro h0
        apply hg
        rw [hgrad p, h0, mul_zero, zero_smul]
      have hsq_pos : 0 < (p 0 - 100) ^ 2 := lt_of_le_of_ne (sq_nonneg _) hsq_ne.symm
      linarith
  have hodd3 : Odd (3 : ℕ) := by decide
  have hτ_comp : ODE.IsCompleteLyapunovOn ⊤ U X τ := by
    rw [ODE.isCompleteLyapunovOn_iff]
    refine ⟨hτ_lyap, fun p _ t ht _ ↦ ?_, ?_, ?_⟩
    · rw [ODE.localFlow_const_drift]
      dsimp only [τ]
      have he0 : e₀ 0 = 1 := by simp [e₀]
      have hadd : (p + t • e₀) 0 = p 0 + t := by simp [he0]
      rw [hadd]
      have hlt_sub : p 0 - 100 < p 0 + t - 100 := by linarith
      have hlt_pow : (p 0 - 100) ^ 3 < (p 0 + t - 100) ^ 3 :=
        hodd3.strictMono_pow hlt_sub
      linarith
    · rw [hR, image_empty]
      exact isNowhereDense_empty
    · rw [hR, image_empty]
      intro _ hr
      exact False.elim hr
  have hlvl_eq : levelHyperSurface U X τ (100 ^ 3) = {0} := by
    ext p
    rw [mem_levelHyperSurface_iff, hR]
    simp only [U, τ, mem_univ, mem_empty_iff_false, not_false_eq_true, and_true, true_and,
      mem_singleton_iff]
    constructor
    · intro hval
      have hcube : (100 - p 0) ^ 3 = (100 : ℝ) ^ 3 := by linarith
      have hinj := hodd3.strictMono_pow.injective hcube
      have hp0 : p 0 = 0 := by linarith
      ext i
      fin_cases i
      exact hp0
    · rintro rfl
      simp
      ring
  have hsec0 : IsLevelSection U X τ (100 ^ 3) {0} := by
    rw [isLevelSection_iff, hlvl_eq, closure_singleton]
    exact ⟨Subset.rfl, ⟨Set.univ, isOpen_univ, (univ_inter _).symm⟩,
      isCompact_singleton, singleton_subset_iff.mpr ⟨mem_univ _, by rw [hR]; simp⟩⟩
  have hclosed_bound : ∀ i : Fin 1,
      ∀ p ∈ closedFlowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
        Dynamics.orbitalDeriv X τ p < -(1 : ℝ) - 3 := by
    intro i p hp
    fin_cases i
    simp only [Fin.zero_eta, zero_add, Nat.cast_ofNat, W] at hp
    rw [mem_closedFlowBox_iff, closure_singleton] at hp
    obtain ⟨t, ht, q, hq, rfl⟩ := hp
    rw [mem_singleton_iff.mp hq, ODE.localFlow_const_drift, zero_add, horb]
    have ht0 : (t • e₀) 0 = t := by simp [e₀]
    rw [ht0]
    have ht_le : t ≤ 2 := ht.2
    have hsq_ge : (98 : ℝ) ^ 2 ≤ (t - 100) ^ 2 := by nlinarith
    linarith
  have hopen_bound : ∀ i : Fin 1,
      ∀ p ∈ flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
        Dynamics.orbitalDeriv X τ p < -(1 : ℝ) - 3 :=
    fun i p hp ↦ hclosed_bound i p (flowBox_subset_closedFlowBox hp)
  have hno_bar : ¬ ∃ τ_bar : EuclideanSpace ℝ (Fin 1) → ℝ,
      EqOn τ_bar τ (U \ ⋃ i : Fin 1, flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)) ∧
        {p ∈ U | gradient τ_bar p = 0} = ODE.chainRecurrentSetOn U X := by
    rintro ⟨τ_bar, heq_out, hcrit_eq⟩
    let p_crit : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • e₀
    let O : Set (EuclideanSpace ℝ (Fin 1)) :=
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)ᶜ
    have hO_open : IsOpen O := isClosed_closedBall.isOpen_compl
    have hp_crit_O : p_crit ∈ O := by
      change p_crit ∉ Metric.closedBall 0 2
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [p_crit]
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
      norm_num
    have hO_sub : O ⊆ U \ ⋃ i : Fin 1, flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ) := by
      intro x hxO
      refine ⟨mem_univ x, fun hxU ↦ hxO ?_⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
      fin_cases i
      simp only [Fin.zero_eta, zero_add, Nat.cast_ofNat, W, mem_flowBox_iff] at hxi
      obtain ⟨t, ht, q, hq, rfl⟩ := hxi
      rw [mem_singleton_iff.mp hq, ODE.localFlow_const_drift, zero_add,
        Metric.mem_closedBall, dist_zero_right, norm_smul, PiLp.norm_single,
        norm_one, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hgrad_bar : gradient τ_bar p_crit = 0 := by
      have hev : τ_bar =ᶠ[𝓝 p_crit] τ :=
        Filter.eventually_of_mem (hO_open.mem_nhds hp_crit_O) (heq_out.mono hO_sub)
      have hgrad_eq : gradient τ_bar p_crit = gradient τ p_crit := by
        simp only [gradient, hev.fderiv_eq]
      rw [hgrad_eq, hgrad p_crit]
      have hp0 : p_crit 0 = 100 := by simp [p_crit, e₀]
      rw [hp0, sub_self]
      simp
    have hmem_crit : p_crit ∈ {p ∈ U | gradient τ_bar p = 0} := ⟨mem_univ _, hgrad_bar⟩
    rw [hcrit_eq, hR] at hmem_crit
    exact hmem_crit
  refine ⟨isOpen_univ, contDiffOn_const, hc, isCompact_singleton, ?_, hτ_comp, ?_, ?_, ?_,
    hclosed_bound, hopen_bound, hno_bar⟩
  · rw [hR, Set.sdiff_empty]
    exact subset_univ _
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij.ne
  · intro i
    fin_cases i
    exact ⟨hsec0, hsec0, by rw [closure_singleton]⟩
  · refine singleton_subset_iff.mpr (mem_iUnion.mpr ⟨0, ?_⟩)
    exact self_subset_flowBox one_pos (mem_singleton 0)

end CriticalSetSharpness

end Papers.arxiv_2107_00634
