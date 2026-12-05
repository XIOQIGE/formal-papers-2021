module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anshu Mukherjee, Vaibhav Kumar, Eduard
   Jorswieck, Björn Ottersten, Le-Nam Tran, "On the Optimality of the Stationary Solution of
   Secrecy Rate Maximization for MIMO Wiretap Channel", arXiv:2105.11415 (v1),
   https://arxiv.org/abs/2105.11415. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_11415.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Surrogate Lower Bound and Water-Filling Projection onto $\mathcal{Q}(P_T)$

Formalization of Section IV-A (Eqs. 25–27) of *On the Optimality of the Stationary Solution of
Secrecy Rate Maximization for MIMO Wiretap Channel* (`arXiv:2105.11415v1`): the quadratic
surrogate model $\mu_\beta(\mathbf{Q}; \bar{\mathbf{Q}})$, the Nesterov descent lower bound for
$\beta \ge L$, the unique Frobenius-norm projection $\Pi_{\mathcal{Q}}(\mathbf{X})$ onto the
sum-power feasible set $\mathcal{Q}(P_T)$, its closed-form spectral water-filling formula, and a
concrete counterexample showing the necessity of $c \ge 0$ (and complementary slackness) in Eq. 27
when $\sum_i [x_i]_+ < P_T$.

## Main declarations

* **Quadratic surrogate (Eq. 25)**: `posSemidef_add_smul_sub_of_mem_Icc`,
  `IsHermitian.abs_trace_re_mul_le_frobenius_norm`, `quadSurrogate`, `quadSurrogate_self`,
  `quadSurrogate_anti_beta`, `hasDerivAt_secrecyRate_at`, `quadSurrogate_le_secrecyRate`.
* **Frobenius projection onto $\mathcal{Q}(P_T)$**: `IsFeasibleProjection`,
  `exists_isFeasibleProjection`, `projectFeasible`, `isFeasibleProjection_projectFeasible`,
  `projectFeasible_mem`, `isFeasibleProjection_iff_variational`,
  `IsFeasibleProjection.eq_projectFeasible`, `projectFeasible_eq_self_of_mem`,
  `projectFeasible_variational`.
* **Water-filling spectral projection (Eqs. 26–27)**: `waterFillingMatrix`,
  `posSemidef_waterFillingMatrix`, `trace_re_waterFillingMatrix`,
  `waterFillingMatrix_eq_projectFeasible`, `waterFillingMatrix_eq_projectFeasible_of_sum_eq`,
  `exists_waterFilling_root_of_le_sum`, `exists_waterFilling_level`,
  `waterFilling_eq_sum_counterexample`.

## Source correspondence

Corresponds to `Letter_final_draft.tex`, Section IV-A
(Eqs. 25–27, lines 483–530).

## Formalization Notes

See `README.md#formalization-notes` for the water-filling root condition in Eq. (27)
(`Letter_final_draft.tex:522–530`, `arXiv:2105.11415v1`), formally witnessed by
`waterFilling_eq_sum_counterexample` and sharply repaired by `exists_waterFilling_level` and
`waterFillingMatrix_eq_projectFeasible`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2105_11415

variable {Nt Nr Ne : Type*}

/-! ### 1. Section IV-A: Quadratic Surrogate Model $\mu_\beta$ (Eq. 25) and Nesterov Lower Bound -/

section QuadraticSurrogate

/-- Convex segment positive semidefiniteness for PSD $Q, \bar{Q}$ and $t \in [0, 1]$. -/
theorem posSemidef_add_smul_sub_of_mem_Icc {Q Qbar : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) (hQbar : Qbar.PosSemidef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Q + (t : ℂ) • (Qbar - Q)).PosSemidef := by
  have hcomb : Q + (t : ℂ) • (Qbar - Q) = ((1 - t : ℝ) : ℂ) • Q + (t : ℂ) • Qbar := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hcomb]
  exact (PosSemidef.ofReal_smul hQ (sub_nonneg.mpr ht.2)).add (PosSemidef.ofReal_smul hQbar ht.1)

/-- Cauchy–Schwarz inequality for the real trace pairing of two Hermitian matrices. -/
theorem IsHermitian.abs_trace_re_mul_le_frobenius_norm {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |((A * B).trace).re| ≤ ‖A‖ * ‖B‖ := by
  let X := Matrix.HermFrobenius.ofIsHermitian A hA; let Y := Matrix.HermFrobenius.ofIsHermitian B hB
  have hinner : inner ℝ X Y = ((A * B).trace).re := Matrix.HermFrobenius.inner_eq_re_trace_mul X Y
  rw [← hinner]; exact abs_real_inner_le_norm X Y

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- The quadratic surrogate model $\mu_\beta(Q; \bar{Q})$ of $C_s$ around $Q$. -/
noncomputable def quadSurrogate (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (beta : ℝ)
    (Q Qbar : Matrix Nt Nt ℂ) : ℝ :=
  secrecyRate H G Q + ((secrecyGrad H G Q * (Qbar - Q)).trace).re - (beta / 2) * ‖Qbar - Q‖ ^ 2

/-- Definitional equation for `quadSurrogate`. -/
theorem quadSurrogate_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (beta : ℝ)
    (Q Qbar : Matrix Nt Nt ℂ) : quadSurrogate H G beta Q Qbar =
      secrecyRate H G Q + ((secrecyGrad H G Q * (Qbar - Q)).trace).re -
        (beta / 2) * ‖Qbar - Q‖ ^ 2 := rfl

/-- At $\bar{\mathbf{Q}} = \mathbf{Q}$, $\mu_\beta(\mathbf{Q}; \mathbf{Q}) = C_s(\mathbf{Q})$. -/
@[simp, grind =] theorem quadSurrogate_self (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (beta : ℝ)
    (Q : Matrix Nt Nt ℂ) : quadSurrogate H G beta Q Q = secrecyRate H G Q := by simp [quadSurrogate]

/-- Monotonicity of `quadSurrogate` with respect to the step-size parameter $\beta$. -/
theorem quadSurrogate_anti_beta (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {beta₁ beta₂ : ℝ}
    (hbeta : beta₁ ≤ beta₂) (Q Qbar : Matrix Nt Nt ℂ) :
    quadSurrogate H G beta₂ Q Qbar ≤ quadSurrogate H G beta₁ Q Qbar := by
  simp only [quadSurrogate_def]; nlinarith [sq_nonneg ‖Qbar - Q‖]

/-- Directional derivative of $s \mapsto C_s(Q + s\Delta)$ at $t \in \mathbb{R}$. -/
theorem hasDerivAt_secrecyRate_at (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {Q Δ : Matrix Nt Nt ℂ} {t : ℝ} (hQt : (Q + (t : ℂ) • Δ).PosSemidef) (hΔ : Δ.IsHermitian) :
    HasDerivAt (fun s : ℝ ↦ secrecyRate H G (Q + (s : ℂ) • Δ))
      (((secrecyGrad H G (Q + (t : ℂ) • Δ) * Δ).trace).re) t := by
  let φ : ℝ → ℝ := fun s ↦ s - t
  have h0 : HasDerivAt (fun u : ℝ ↦ secrecyRate H G ((Q + (t : ℂ) • Δ) + (u : ℂ) • Δ))
      (((secrecyGrad H G (Q + (t : ℂ) • Δ) * Δ).trace).re) (φ t) := by
    simpa [φ] using hasDerivAt_secrecyRate H G hQt hΔ
  have hcomp := HasDerivAt.comp t h0 ((hasDerivAt_id t).sub_const t); rw [mul_one] at hcomp
  have hfn : ((fun u : ℝ ↦ secrecyRate H G ((Q + (t : ℂ) • Δ) + (u : ℂ) • Δ)) ∘ φ) =
        fun s : ℝ ↦ secrecyRate H G (Q + (s : ℂ) • Δ) := by
    ext s; simp only [φ, Function.comp_apply, add_assoc, ← add_smul]; push_cast; rw [add_sub_cancel]
  rwa [hfn] at hcomp

/-- Quadratic surrogate lower bound $\mu_\beta(Q; \bar{Q}) \le C_s(\bar{Q})$ for $\beta \ge L$. -/
theorem quadSurrogate_le_secrecyRate [DecidableEq Nt] (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {beta : ℝ} {Q Qbar : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) (hQbar : Qbar.PosSemidef)
    (hbeta : secrecyGradLipschitz H G ≤ beta) :
    quadSurrogate H G beta Q Qbar ≤ secrecyRate H G Qbar := by
  let Δ : Matrix Nt Nt ℂ := Qbar - Q
  have hΔ : Δ.IsHermitian := hQbar.isHermitian.sub hQ.isHermitian
  let g : ℝ → ℝ := fun t ↦
    secrecyRate H G (Q + (t : ℂ) • Δ) - secrecyRate H G Q -
      t * ((secrecyGrad H G Q * Δ).trace).re + (beta / 2) * t ^ 2 * ‖Δ‖ ^ 2
  let g' : ℝ → ℝ := fun t ↦
    (((secrecyGrad H G (Q + (t : ℂ) • Δ) - secrecyGrad H G Q) * Δ).trace).re + beta * t * ‖Δ‖ ^ 2
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hQt : (Q + (t : ℂ) • Δ).PosSemidef := posSemidef_add_smul_sub_of_mem_Icc hQ hQbar ht
    have hd1 := hasDerivAt_secrecyRate_at H G hQt hΔ
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * ((secrecyGrad H G Q * Δ).trace).re)
        (((secrecyGrad H G Q * Δ).trace).re) t := by
      simpa using (hasDerivAt_id t).mul_const (((secrecyGrad H G Q * Δ).trace).re)
    have hd3 : HasDerivAt (fun s : ℝ ↦ (beta / 2) * s ^ 2 * ‖Δ‖ ^ 2) (beta * t * ‖Δ‖ ^ 2) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
      convert (hpow.const_mul (beta / 2)).mul_const (‖Δ‖ ^ 2) using 1; ring
    convert ((hd1.sub_const (secrecyRate H G Q)).sub hd2).add hd3 using 1
    simp only [g', Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hg' (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ g' t := by
    have hQt : (Q + (t : ℂ) • Δ).PosSemidef :=
      posSemidef_add_smul_sub_of_mem_Icc hQ hQbar ⟨ht.1, ht.2.le⟩
    have hdiff_herm : (secrecyGrad H G (Q + (t : ℂ) • Δ) - secrecyGrad H G Q).IsHermitian :=
      (isHermitian_secrecyGrad H G hQt).sub (isHermitian_secrecyGrad H G hQ)
    have hcs := IsHermitian.abs_trace_re_mul_le_frobenius_norm hdiff_herm hΔ
    have hlip := frobenius_norm_secrecyGrad_sub_le_lipschitz H G hQt hQ
    have hnorm_t : ‖(Q + (t : ℂ) • Δ) - Q‖ = t * ‖Δ‖ := by
      rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [hnorm_t] at hlip
    have habs_le : |(((secrecyGrad H G (Q + (t : ℂ) • Δ) - secrecyGrad H G Q) * Δ).trace).re| ≤
          beta * t * ‖Δ‖ ^ 2 := by
      calc |(((secrecyGrad H G (Q + (t : ℂ) • Δ) - secrecyGrad H G Q) * Δ).trace).re|
          ≤ ‖secrecyGrad H G (Q + (t : ℂ) • Δ) - secrecyGrad H G Q‖ * ‖Δ‖ := hcs
        _ ≤ (secrecyGradLipschitz H G * (t * ‖Δ‖)) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg Δ)
        _ = secrecyGradLipschitz H G * (t * ‖Δ‖ ^ 2) := by ring
        _ ≤ beta * (t * ‖Δ‖ ^ 2) := mul_le_mul_of_nonneg_right hbeta (mul_nonneg ht.1 (sq_nonneg _))
        _ = beta * t * ‖Δ‖ ^ 2 := by ring
    have hneg_le := neg_le_of_abs_le habs_le
    change 0 ≤ (((secrecyGrad H G (Q + (t : ℂ) • Δ) - secrecyGrad H G Q) * Δ).trace).re +
      beta * t * ‖Δ‖ ^ 2
    linarith
  have hg1_nonneg : 0 ≤ g 1 :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ : ℝ ↦ (0 : ℝ)) (f' := fun _ : ℝ ↦ (0 : ℝ)) (a := 0) (b := 1)
      continuousOn_const (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ))
      (by simp [g]) hcont (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      hg' (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = secrecyRate H G Qbar - quadSurrogate H G beta Q Qbar := by
    simp only [g, quadSurrogate_def, Δ, Complex.ofReal_one, one_smul, add_sub_cancel, one_mul,
      one_pow]
    ring
  linarith

end QuadraticSurrogate

/-! ### 2. Section IV-A: Projection $\Pi_{\mathcal{Q}}$ onto $\mathcal{Q}(P_T)$ and Water-Filling -/

section ProjectionAndWaterFilling

variable [Fintype Nt]

/-- Predicate asserting that $W$ is a Frobenius-norm projection of $X$ onto $\mathcal{Q}(P_T)$. -/
def IsFeasibleProjection (P_T : ℝ) (X W : Matrix Nt Nt ℂ) : Prop :=
  W ∈ feasibleSet P_T ∧ ∀ U ∈ feasibleSet P_T, ‖W - X‖ ≤ ‖U - X‖

/-- Definitional equation for `IsFeasibleProjection`. -/
theorem isFeasibleProjection_def (P_T : ℝ) (X W : Matrix Nt Nt ℂ) : IsFeasibleProjection P_T X W =
      (W ∈ feasibleSet P_T ∧ ∀ U ∈ feasibleSet P_T, ‖W - X‖ ≤ ‖U - X‖) := rfl

/-- Logical equivalence unfolding `IsFeasibleProjection`. -/
@[simp, grind =]
theorem isFeasibleProjection_iff {P_T : ℝ} {X W : Matrix Nt Nt ℂ} : IsFeasibleProjection P_T X W ↔
      W ∈ feasibleSet P_T ∧ ∀ U ∈ feasibleSet P_T, ‖W - X‖ ≤ ‖U - X‖ := .rfl

/-- For $P_T \ge 0$, every matrix $X$ admits a Frobenius-norm projection onto $\mathcal{Q}(P_T)$. -/
theorem exists_isFeasibleProjection {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ) :
    ∃ W : Matrix Nt Nt ℂ, IsFeasibleProjection P_T X W := by
  have hcont : ContinuousOn (fun U : Matrix Nt Nt ℂ ↦ ‖U - X‖) (feasibleSet P_T) :=
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨W, hmem, hmin⟩ :=
    (isCompact_feasibleSet P_T).exists_isMinOn (nonempty_feasibleSet hP) hcont
  exact ⟨W, hmem, fun U hU ↦ hmin hU⟩

/-- The Frobenius-norm projection operator $\Pi_{\mathcal{Q}}(X)$ onto $\mathcal{Q}(P_T)$. -/
noncomputable def projectFeasible (P_T : ℝ) (X : Matrix Nt Nt ℂ) : Matrix Nt Nt ℂ :=
  if hP : 0 ≤ P_T then (exists_isFeasibleProjection hP X).choose else 0

/-- Definitional equation for `projectFeasible`. -/
theorem projectFeasible_def (P_T : ℝ) (X : Matrix Nt Nt ℂ) : projectFeasible P_T X =
      if hP : 0 ≤ P_T then (exists_isFeasibleProjection hP X).choose else 0 := rfl

/-- For $P_T \ge 0$, `projectFeasible P_T X` satisfies `IsFeasibleProjection P_T X`. -/
theorem isFeasibleProjection_projectFeasible {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ) :
    IsFeasibleProjection P_T X (projectFeasible P_T X) := by
  rw [projectFeasible_def, dite_eq_left_of_eq_true (eq_true hP)]
  exact (exists_isFeasibleProjection hP X).choose_spec

/-- For $P_T \ge 0$, $\Pi_{\mathcal{Q}}(\mathbf{X}) \in \mathcal{Q}(P_T)$. -/
theorem projectFeasible_mem {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ) :
    projectFeasible P_T X ∈ feasibleSet P_T := (isFeasibleProjection_projectFeasible hP X).1

/-- For $P_T \ge 0$, $\Pi_{\mathcal{Q}}(\mathbf{X})$ is positive semidefinite. -/
theorem posSemidef_projectFeasible {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ) :
    (projectFeasible P_T X).PosSemidef := (projectFeasible_mem hP X).1

/-- For $P_T \ge 0$, $\Pi_{\mathcal{Q}}(\mathbf{X})$ is Hermitian. -/
theorem isHermitian_projectFeasible {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ) :
    (projectFeasible P_T X).IsHermitian := (posSemidef_projectFeasible hP X).isHermitian

/-- For $P_T \ge 0$, $\mathrm{Re}\,\mathrm{tr}(\Pi_{\mathcal{Q}}(\mathbf{X})) \le P_T$. -/
theorem trace_re_projectFeasible_le {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ) :
    ((projectFeasible P_T X).trace).re ≤ P_T := (projectFeasible_mem hP X).2

/-- For $P_T \ge 0$ and $U \in \mathcal{Q}(P_T)$, $\|\Pi_{\mathcal{Q}}(X) - X\| \le \|U - X\|$. -/
theorem frobenius_norm_projectFeasible_sub_le {P_T : ℝ} (hP : 0 ≤ P_T) (X : Matrix Nt Nt ℂ)
    {U : Matrix Nt Nt ℂ} (hU : U ∈ feasibleSet P_T) :
    ‖projectFeasible P_T X - X‖ ≤ ‖U - X‖ := (isFeasibleProjection_projectFeasible hP X).2 U hU

/-- Polarization identity for the squared Frobenius norm of the difference of Hermitian matrices. -/
theorem IsHermitian.frobenius_norm_sub_sq {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * ((A * B).trace).re + ‖B‖ ^ 2 := by
  have hAB : (A - B).IsHermitian := hA.sub hB
  rw [frobenius_norm_sq_eq_trace_re (A - B), hAB.eq, frobenius_norm_sq_eq_trace_re A,
    frobenius_norm_sq_eq_trace_re B, hA.eq, hB.eq]
  have htr : ((A - B) * (A - B)).trace = (A * A).trace - (A * B).trace - (B * A).trace +
      (B * B).trace := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]; abel
  rw [htr, Matrix.trace_mul_comm B A]; simp only [Complex.add_re, Complex.sub_re]; ring

/-- Three-point Frobenius law of cosines for Hermitian matrices $U, X, W$. -/
theorem IsHermitian.frobenius_three_point_identity {n : Type*} [Fintype n]
    {U X W : Matrix n n ℂ} (hU : U.IsHermitian) (hX : X.IsHermitian) (hW : W.IsHermitian) :
    ‖U - X‖ ^ 2 - ‖W - X‖ ^ 2 = ‖U - W‖ ^ 2 - 2 * (((X - W) * (U - W)).trace).re := by
  have hsplit : U - X = (U - W) - (X - W) := by abel
  rw [hsplit, IsHermitian.frobenius_norm_sub_sq (hU.sub hW) (hX.sub hW), norm_sub_rev W X,
    Matrix.trace_mul_comm (U - W) (X - W)]
  ring

/-- First-order variational inequality characterization of $\Pi_{\mathcal{Q}}(\mathbf{X})$. -/
theorem isFeasibleProjection_iff_variational {P_T : ℝ} {X W : Matrix Nt Nt ℂ} (hX : X.IsHermitian) :
    IsFeasibleProjection P_T X W ↔
      W ∈ feasibleSet P_T ∧ ∀ U ∈ feasibleSet P_T, (((X - W) * (U - W)).trace).re ≤ 0 := by
  refine ⟨fun ⟨hW_mem, hmin⟩ ↦ ⟨hW_mem, fun U hU ↦ ?_⟩,
    fun ⟨hW_mem, hvar⟩ ↦ ⟨hW_mem, fun U hU ↦ ?_⟩⟩
  · have hW_herm : W.IsHermitian := hW_mem.1.isHermitian
    have hineq (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
        2 * (((X - W) * (U - W)).trace).re ≤ t * ‖U - W‖ ^ 2 := by
      let Ut : Matrix Nt Nt ℂ := (1 - t) • W + t • U
      have hUt_mem : Ut ∈ feasibleSet P_T :=
        convex_feasibleSet P_T hW_mem hU (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      have hUt_sub : Ut - W = (t : ℂ) • (U - W) := by
        ext i j
        simp only [Ut, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
          smul_eq_mul]
        push_cast; ring
      have hle_sq : 0 ≤ ‖Ut - X‖ ^ 2 - ‖W - X‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hmin Ut hUt_mem) 2)
      rw [IsHermitian.frobenius_three_point_identity hUt_mem.1.isHermitian hX hW_herm, hUt_sub,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, mul_pow, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hle_sq
      have hpos : 0 < t := ht.1; nlinarith
    by_contra hpos; push Not at hpos
    let t₀ : ℝ := min 1 ((((X - W) * (U - W)).trace).re / (‖U - W‖ ^ 2 + 1))
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hpos (by positivity))
    have h1 := hineq t₀ ⟨ht₀_pos, min_le_left _ _⟩
    have h2 : t₀ * (‖U - W‖ ^ 2 + 1) ≤ (((X - W) * (U - W)).trace).re :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [sq_nonneg ‖U - W‖]
  · have h3 := IsHermitian.frobenius_three_point_identity hU.1.isHermitian hX hW_mem.1.isHermitian
    have hvarU := hvar U hU
    have hdiff_nonneg : 0 ≤ ‖U - X‖ ^ 2 - ‖W - X‖ ^ 2 := by nlinarith [sq_nonneg ‖U - W‖]
    have hsqrt := Real.sqrt_le_sqrt (sub_nonneg.mp hdiff_nonneg)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Uniqueness of the Frobenius-norm projection onto $\mathcal{Q}(P_T)$. -/
theorem IsFeasibleProjection.eq_projectFeasible {P_T : ℝ} {X W : Matrix Nt Nt ℂ}
    (hX : X.IsHermitian) (hW : IsFeasibleProjection P_T X W) : W = projectFeasible P_T X := by
  have hP : 0 ≤ P_T := (PosSemidef.trace_re_nonneg hW.1.1).trans hW.1.2
  have hproj := isFeasibleProjection_projectFeasible hP X
  have hvar := ((isFeasibleProjection_iff_variational hX).mp hW).2 (projectFeasible P_T X) hproj.1
  have hle_sq : ‖projectFeasible P_T X - X‖ ^ 2 - ‖W - X‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (hproj.2 W hW.1) 2)
  have h3 := IsHermitian.frobenius_three_point_identity (isHermitian_projectFeasible hP X) hX
    hW.1.1.isHermitian
  have hnorm_zero : ‖projectFeasible P_T X - W‖ = 0 := by
    nlinarith [norm_nonneg (projectFeasible P_T X - W)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Projection onto $\mathcal{Q}(P_T)$ is idempotent on feasible points. -/
@[simp, grind =] theorem projectFeasible_eq_self_of_mem {P_T : ℝ} {X : Matrix Nt Nt ℂ}
    (hX : X ∈ feasibleSet P_T) : projectFeasible P_T X = X := by
  symm
  refine IsFeasibleProjection.eq_projectFeasible hX.1.isHermitian ⟨hX, fun U _ ↦ ?_⟩
  rw [sub_self, norm_zero]; exact norm_nonneg _

/-- Variational inequality for `projectFeasible P_T X` when $X$ is Hermitian and $P_T \ge 0$. -/
theorem projectFeasible_variational {P_T : ℝ} (hP : 0 ≤ P_T) {X : Matrix Nt Nt ℂ}
    (hX : X.IsHermitian) {U : Matrix Nt Nt ℂ} (hU : U ∈ feasibleSet P_T) :
    (((X - projectFeasible P_T X) * (U - projectFeasible P_T X)).trace).re ≤ 0 :=
  ((isFeasibleProjection_iff_variational hX).mp (isFeasibleProjection_projectFeasible hP X)).2 U hU

variable [DecidableEq Nt]

/-- Water-filling matrix $U\mathrm{diag}([x - c]_+)U^\dagger$ at water-level $c \in \mathbb{R}$. -/
noncomputable def waterFillingMatrix {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) (c : ℝ) :
    Matrix Nt Nt ℂ :=
  (hX.eigenvectorUnitary : Matrix Nt Nt ℂ) *
    Matrix.diagonal (fun i : Nt ↦ ((max (hX.eigenvalues i - c) 0 : ℝ) : ℂ)) *
    (hX.eigenvectorUnitary : Matrix Nt Nt ℂ)ᴴ

/-- Definitional equation for `waterFillingMatrix`. -/
theorem waterFillingMatrix_def {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) (c : ℝ) :
    waterFillingMatrix hX c =
      (hX.eigenvectorUnitary : Matrix Nt Nt ℂ) *
        Matrix.diagonal (fun i : Nt ↦ ((max (hX.eigenvalues i - c) 0 : ℝ) : ℂ)) *
        (hX.eigenvectorUnitary : Matrix Nt Nt ℂ)ᴴ := rfl

/-- The water-filling matrix is always positive semidefinite. -/
theorem posSemidef_waterFillingMatrix {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) (c : ℝ) :
    (waterFillingMatrix hX c).PosSemidef := by
  have hD : (Matrix.diagonal (fun i : Nt ↦ ((max (hX.eigenvalues i - c) 0 : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      rw [RCLike.nonneg_iff]; exact ⟨le_max_right _ _, by simp⟩
  exact hD.mul_mul_conjTranspose_same (hX.eigenvectorUnitary : Matrix Nt Nt ℂ)

/-- The water-filling matrix is Hermitian. -/
theorem isHermitian_waterFillingMatrix {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) (c : ℝ) :
    (waterFillingMatrix hX c).IsHermitian := (posSemidef_waterFillingMatrix hX c).isHermitian

/-- The real trace of `waterFillingMatrix hX c` equals $\sum_i [\lambda_i(X) - c]_+$. -/
@[simp, grind =]
theorem trace_re_waterFillingMatrix {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) (c : ℝ) :
    ((waterFillingMatrix hX c).trace).re = ∑ i : Nt, max (hX.eigenvalues i - c) 0 := by
  let U : Matrix Nt Nt ℂ := hX.eigenvectorUnitary
  let D : Matrix Nt Nt ℂ := Matrix.diagonal (fun i : Nt ↦ ((max (hX.eigenvalues i - c) 0 : ℝ) : ℂ))
  have hU_star_mul : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have htr : (waterFillingMatrix hX c).trace = D.trace := by
    change (U * D * Uᴴ).trace = D.trace
    rw [Matrix.trace_mul_cycle U D Uᴴ, hU_star_mul, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

/-- Whenever $\sum_i [\lambda_i(X) - c]_+ \le P_T$, `waterFillingMatrix hX c` is feasible. -/
theorem waterFillingMatrix_mem_feasibleSet {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) {c P_T : ℝ}
    (hsum : (∑ i : Nt, max (hX.eigenvalues i - c) 0) ≤ P_T) :
    waterFillingMatrix hX c ∈ feasibleSet P_T :=
  ⟨posSemidef_waterFillingMatrix hX c, by rwa [trace_re_waterFillingMatrix]⟩

/-- Closed-form water-filling characterization of the projection $\Pi_{\mathcal{Q}}(\mathbf{X})$. -/
theorem waterFillingMatrix_eq_projectFeasible {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian)
    {c P_T : ℝ} (hc : 0 ≤ c) (hsum : (∑ i : Nt, max (hX.eigenvalues i - c) 0) ≤ P_T)
    (hslack : c * ((∑ i : Nt, max (hX.eigenvalues i - c) 0) - P_T) = 0) :
    waterFillingMatrix hX c = projectFeasible P_T X := by
  refine IsFeasibleProjection.eq_projectFeasible hX ?_
  rw [isFeasibleProjection_iff_variational hX]
  refine ⟨waterFillingMatrix_mem_feasibleSet hX hsum, fun W hW ↦ ?_⟩
  let U : Matrix Nt Nt ℂ := hX.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hX.eigenvectorUnitary
  let d_pos : Nt → ℝ := fun i ↦ max (hX.eigenvalues i - c) 0
  let d_neg : Nt → ℝ := fun i ↦ max (c - hX.eigenvalues i) 0
  let D_pos : Matrix Nt Nt ℂ := Matrix.diagonal (fun i ↦ ((d_pos i : ℝ) : ℂ))
  let D_neg : Matrix Nt Nt ℂ := Matrix.diagonal (fun i ↦ ((d_neg i : ℝ) : ℂ))
  let S : Matrix Nt Nt ℂ := U * D_neg * Uᴴ
  have hS_psd : S.PosSemidef := by
    have hD_neg : D_neg.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      rw [RCLike.nonneg_iff]; exact ⟨le_max_right _ _, by simp⟩
    exact hD_neg.mul_mul_conjTranspose_same U
  have hX_spec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]; exact hX.spectral_theorem
  have hD_diff : Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) - D_pos =
      (c : ℂ) • (1 : Matrix Nt Nt ℂ) - D_neg := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hreal : hX.eigenvalues i - d_pos i = c - d_neg i := by
        dsimp [d_pos, d_neg]; rcases le_total c (hX.eigenvalues i) with hle | hle
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      have hC := congrArg Complex.ofReal hreal; push_cast at hC; simpa [D_pos, D_neg] using hC
    · simp [D_pos, D_neg, hij, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]
  have hX_sub : X - waterFillingMatrix hX c = (c : ℂ) • (1 : Matrix Nt Nt ℂ) - S := by
    have h1 : X - waterFillingMatrix hX c =
        U * (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) - D_pos) * Uᴴ := by
      conv_lhs => lhs; rw [hX_spec]
      rw [waterFillingMatrix_def]; simp only [U, D_pos, d_pos, Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, hD_diff]
    simp only [S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU_mul]
  have hD_orth : D_neg * D_pos = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D_neg, D_pos, d_neg, d_pos, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.zero_apply]
      have horth : max (c - hX.eigenvalues i) 0 * max (hX.eigenvalues i - c) 0 = 0 := by
        rcases le_total c (hX.eigenvalues i) with hle | hle
        · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
        · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      exact_mod_cast horth
    · simp [D_neg, D_pos, hij, Matrix.diagonal_apply_ne]
  have hS_orth : S * waterFillingMatrix hX c = 0 := by
    change (U * D_neg * Uᴴ) * (U * D_pos * Uᴴ) = 0
    calc (U * D_neg * Uᴴ) * (U * D_pos * Uᴴ)
        = U * D_neg * (Uᴴ * U) * D_pos * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D_neg * D_pos) * Uᴴ := by
          rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hD_orth, Matrix.mul_zero, Matrix.zero_mul]
  have hSW_nonneg : 0 ≤ ((S * W).trace).re := hS_psd.hermTraceInner_nonneg hW.1
  have htr : (((X - waterFillingMatrix hX c) * (W - waterFillingMatrix hX c)).trace).re =
      c * ((W.trace).re - P_T) - ((S * W).trace).re := by
    rw [hX_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, hS_orth, sub_zero,
      Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, trace_re_waterFillingMatrix]
    linarith [hslack]
  rw [htr]
  have hcW : c * ((W.trace).re - P_T) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hW.2)
  linarith

/-- Water-filling projection formula when $c \ge 0$ satisfies the trace equality. -/
theorem waterFillingMatrix_eq_projectFeasible_of_sum_eq {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian)
    {c P_T : ℝ} (hc : 0 ≤ c) (hroot : (∑ i : Nt, max (hX.eigenvalues i - c) 0) = P_T) :
    waterFillingMatrix hX c = projectFeasible P_T X :=
  waterFillingMatrix_eq_projectFeasible hX hc hroot.le (by rw [hroot, sub_self, mul_zero])

/-- Existence of a water-filling root $c \in [0, \sigma_{\max}(X)]$ when $P_T$ is bounded. -/
theorem exists_waterFilling_root_of_le_sum {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) {P_T : ℝ}
    (hP : 0 ≤ P_T) (hle : P_T ≤ ∑ i : Nt, max (hX.eigenvalues i) 0) :
    ∃ c ∈ Set.Icc 0 (maxEigenvalue X),
      (∑ i : Nt, max (hX.eigenvalues i - c) 0) = P_T ∧
        waterFillingMatrix hX c = projectFeasible P_T X := by
  let φ : ℝ → ℝ := fun c ↦ ∑ i : Nt, max (hX.eigenvalues i - c) 0
  have hcont : Continuous φ := by fun_prop
  have hφ_max : φ (maxEigenvalue X) = 0 := Finset.sum_eq_zero fun i _ ↦
    max_eq_right (sub_nonpos.mpr (IsHermitian.eigenvalues_le_maxEigenvalue hX i))
  have hmem_Icc : P_T ∈ Set.Icc (φ (maxEigenvalue X)) (φ 0) := by
    rw [hφ_max]; simp only [φ, sub_zero]; exact ⟨hP, hle⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc' (maxEigenvalue_nonneg X) hcont.continuousOn hmem_Icc
  exact ⟨c, hc_mem, hc_eq, waterFillingMatrix_eq_projectFeasible_of_sum_eq hX hc_mem.1 hc_eq⟩

/-- Unconditional existence of a water-filling level $c \ge 0$ for any $P_T \ge 0$. -/
theorem exists_waterFilling_level {X : Matrix Nt Nt ℂ} (hX : X.IsHermitian) {P_T : ℝ}
    (hP : 0 ≤ P_T) : ∃ c : ℝ, 0 ≤ c ∧ (∑ i : Nt, max (hX.eigenvalues i - c) 0) ≤ P_T ∧
      c * ((∑ i : Nt, max (hX.eigenvalues i - c) 0) - P_T) = 0 ∧
      waterFillingMatrix hX c = projectFeasible P_T X := by
  rcases le_total P_T (∑ i : Nt, max (hX.eigenvalues i) 0) with hle | hge
  · obtain ⟨c, hc, hroot, heq⟩ := exists_waterFilling_root_of_le_sum hX hP hle
    exact ⟨c, hc.1, hroot.le, by rw [hroot, sub_self, mul_zero], heq⟩
  · have hsum0 : (∑ i : Nt, max (hX.eigenvalues i - 0) 0) ≤ P_T := by simpa using hge
    exact ⟨0, le_rfl, hsum0, zero_mul _,
      waterFillingMatrix_eq_projectFeasible hX le_rfl hsum0 (zero_mul _)⟩

/-- **Counterexample to the unrestricted water-filling root equality**:
for the non-degraded $2 \times 2$ channel $\mathbf{H} = \mathrm{diag}(1, 0)$,
$\mathbf{G} = \mathrm{diag}(0, 1)$, unit power $P_T = 1 > 0$, feasible iterate
$\mathbf{Y} = \mathbf{0} \in \mathcal{Q}(1)$, and step size $\beta = 2$, the pre-projection
gradient step $\mathbf{X} = \mathbf{Y} + \beta^{-1}\nabla C_s(\mathbf{Y}) =
\mathrm{diag}(1/2, -1/2)$ is Hermitian, and $c = -1/2$ solves the equality root condition
$\sum_i [x_i - c]_+ = P_T$, yet `waterFillingMatrix hX c ≠ projectFeasible 1 X`
(the true Frobenius projection onto $\mathcal{Q}(1)$ corresponds to $c = 0$, with trace
$1/2 < 1$). -/
theorem waterFilling_eq_sum_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      0 + (((2 : ℝ)⁻¹ : ℝ) : ℂ) • secrecyGrad H G 0
    IsNonDegradedChannel H G ∧
      (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ feasibleSet (1 : ℝ) ∧
      ∃ (hX : X.IsHermitian),
        (∑ i : Fin 2, max (hX.eigenvalues i - (-1 / 2 : ℝ)) 0) = 1 ∧
        waterFillingMatrix hX (-1 / 2 : ℝ) ≠ projectFeasible 1 X ∧
        waterFillingMatrix hX 0 = projectFeasible 1 X := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let X : Matrix (Fin 2) (Fin 2) ℂ := 0 + (((2 : ℝ)⁻¹ : ℝ) : ℂ) • secrecyGrad H G 0
  have hX_diag : X = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((-1 / 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, H, G, channelDiff_def] ; norm_num
  have hNonDeg : IsNonDegradedChannel H G := by
    refine ⟨fun hD ↦ ?_, fun hR ↦ ?_⟩
    · have h1 := PosSemidef.diag_re_nonneg hD 1
      have hval : (channelDiff H G 1 1).re = -1 := by simp [channelDiff_def, H, G]
      linarith
    · have h0 := PosSemidef.diag_re_nonneg hR 0
      have hval : ((Gᴴ * G - Hᴴ * H) 0 0).re = -1 := by simp [H, G]
      linarith
  have hX : X.IsHermitian := by
    rw [hX_diag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsq : ∀ i : Fin 2, hX.eigenvalues i ^ 2 = 1 / 4 := by
    intro i
    let u := hX.eigenvectorBasis i
    let v : Fin 2 → ℂ := ⇑u
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖u‖ = 1 := hX.eigenvectorBasis.orthonormal.1 i
      have hu0 : u = 0 := by ext j; exact congrFun h0 j
      rw [hu0, norm_zero] at hnorm
      norm_num at hnorm
    have hXv : X *ᵥ v = (hX.eigenvalues i : ℂ) • v := hX.mulVec_eigenvectorBasis i
    have hXX : X * X = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hX_diag]
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> norm_num
    have hXXv : (X * X) *ᵥ v = ((hX.eigenvalues i ^ 2 : ℝ) : ℂ) • v := by
      rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, hXv, smul_smul, ← sq]; push_cast; rfl
    rw [hXX, Matrix.smul_mulVec, Matrix.one_mulVec] at hXXv
    have hsub : (((1 / 4 - hX.eigenvalues i ^ 2 : ℝ) : ℂ)) • v = 0 := by
      rw [Complex.ofReal_sub, sub_smul, sub_eq_zero]; exact hXXv
    have hcoeff : ((1 / 4 - hX.eigenvalues i ^ 2 : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    have hreal : (1 / 4 : ℝ) - hX.eigenvalues i ^ 2 = 0 := by exact_mod_cast hcoeff
    linarith
  have hsum_eig : hX.eigenvalues 0 + hX.eigenvalues 1 = 0 := by
    have htr : X.trace = ∑ i : Fin 2, (hX.eigenvalues i : ℂ) := hX.trace_eq_sum_eigenvalues
    have htr0 : (X.trace).re = 0 := by
      rw [hX_diag]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    rw [htr, Complex.re_sum, Fin.sum_univ_two] at htr0
    simpa using htr0
  have heig_cases :
      (hX.eigenvalues 0 = 1 / 2 ∧ hX.eigenvalues 1 = -1 / 2) ∨
        (hX.eigenvalues 0 = -1 / 2 ∧ hX.eigenvalues 1 = 1 / 2) := by
    have h0 : hX.eigenvalues 0 = 1 / 2 ∨ hX.eigenvalues 0 = -1 / 2 := by
      have : (hX.eigenvalues 0 - 1 / 2) * (hX.eigenvalues 0 + 1 / 2) = 0 := by
        nlinarith [hsq 0]
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases h0 with h0 | h0
    · left; exact ⟨h0, by linarith⟩
    · right; exact ⟨h0, by linarith⟩
  have hsum_neg : (∑ i : Fin 2, max (hX.eigenvalues i - (-1 / 2 : ℝ)) 0) = 1 := by
    rw [Fin.sum_univ_two]
    rcases heig_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num
  have hsum_zero : (∑ i : Fin 2, max (hX.eigenvalues i - 0) 0) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    rcases heig_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num
  have hproj0 : waterFillingMatrix hX 0 = projectFeasible 1 X :=
    waterFillingMatrix_eq_projectFeasible hX le_rfl (by linarith) (zero_mul _)
  refine ⟨hNonDeg, zero_mem_feasibleSet zero_le_one, hX, hsum_neg, ?_, hproj0⟩
  intro heq
  have htr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M.trace).re) (heq.trans hproj0.symm)
  rw [trace_re_waterFillingMatrix, trace_re_waterFillingMatrix, hsum_neg, hsum_zero] at htr
  norm_num at htr

end ProjectionAndWaterFilling

end Papers.arxiv_2105_11415
