module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Haritha, K. V. S. Shiv Chaitanya,
   "Random Matrices and Quantum Hamilton-Jacobi Method", arXiv:2107.06494 (v1),
   https://arxiv.org/abs/2107.06494, DOI: https://doi.org/10.1140/epjs/s11734-021-00363-y.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06494.Defs
public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fokker–Planck Stationarity, Schrödinger Conjugation, and Wick Rotation

Formalization (under standard Lean axioms) of Section 3 of *Random Matrices and Quantum
Hamilton-Jacobi Method* (`arXiv:2107.06494v1`, `main.tex`).

## Source correspondence and errata

* Bridge (`paperFokkerPlanckOp_eq_fokkerPlanckOperator`).
* `\label{pdfo}`, Thm. 2: `gibbsDensity_stationary_fokkerPlanck_on`,
  `gibbsDensity_stationary_fokkerPlanck`, `dysonLogGas_stationary_fokkerPlanck`.
* `\label{hamp}` erratum (`literalPaperTrH_erratum`): literal $\mathrm{Tr}(H)$ fails stationarity.
* `\label{fok}`–`\label{por}`, Thm. 3: `fokkerPlanck_conjugation_schrodinger` (with $\sum_j$),
  `paperFokkerPlanckOp_weighted_skew_symm_formula`, `fokkerPlanck_weighted_symm_iff_gradient`,
  `fokkerPlanck_exp_weighted_symm_iff_gradient`, `fokkerPlanck_unweighted_symm_iff_zero`,
  `fokkerPlanck_unweighted_not_symm_witness`.
* Cor. 1: `literal_corollary1_refuted`,
  `wickRotation_fokkerPlanck_to_schrodinger`, `wickRotation_harmonic_oscillator_witness`,
  `wickRotation_fokkerPlanck_to_timeDepSchrodinger_oneD`.
-/

public section

namespace Papers.arxiv_2107_06494

open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ContDiff

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) x := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
  hasDerivAt_ofReal_comp (hasDerivAt_id u)

private lemma deriv_eq_of_mem_nhds {f g : ℝ → ℝ} {s : Set ℝ} {t₀ val : ℝ}
    (hs : s ∈ 𝓝 t₀) (heq : ∀ t ∈ s, f t = g t) (hg : HasDerivAt g val t₀) : deriv f t₀ = val :=
  (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hs heq)).trans hg.deriv

private lemma coordPartial_diffAt_upd {N : ℕ} {F : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    (j : Fin N) (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x j t)) (x j) :=
  DifferentiableAt.comp (x j) (by simpa [Function.update_eq_self] using hF)
    (differentiable_update_coord x j (x j))

private lemma hasDerivAt_upd_cp {N : ℕ} {F : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    (j : Fin N) (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t : ℝ ↦ F (Function.update x j t)) (coordPartial j F x) (x j) := by
  rw [coordPartial_eq_deriv_update]; exact (coordPartial_diffAt_upd j hF).hasDerivAt

private lemma cp_upd_self {N : ℕ} (j : Fin N) (F : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) (t : ℝ) :
    coordPartial j F (Function.update x j t) = deriv (fun s ↦ F (Function.update x j s)) t := by
  rw [coordPartial_eq_deriv_update, Function.update_self]; simp only [Function.update_idem]

private lemma contDiffAt_cp {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ}
    (hF : ContDiffAt ℝ 2 F x) : ContDiffAt ℝ 1 (coordPartial j F) x :=
  ((hF.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (((hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero).mono
      fun y hy ↦ by rw [coordPartial_apply, hy.lineDeriv_eq_fderiv])

private lemma contDiff_one_cp {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (coordPartial j F) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_cp j (hF.contDiffAt (x := x))

private lemma continuous_cp {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (coordPartial j F) := by
  rw [show coordPartial j F = fun x ↦ fderiv ℝ F x (Pi.single j (1 : ℝ)) from funext fun x ↦ by
    rw [coordPartial_apply, (hF.differentiable one_ne_zero x).lineDeriv_eq_fderiv]]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasCompactSupport_cp {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℝ}
    (hF : HasCompactSupport F) : HasCompactSupport (coordPartial j F) := by
  refine hF.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport F))
  by_contra hnx
  have h : (fun t : ℝ ↦ F (x + t • Pi.single j 1)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hnx).comp_tendsto
      (by simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ x + t • Pi.single j 1) 0).tendsto)
  exact hx (by rw [coordPartial_apply, lineDeriv, h.deriv_eq, deriv_const])

private lemma hasDerivAt_upd_cpC {N : ℕ} {F : (Fin N → ℝ) → ℂ} {x : Fin N → ℝ}
    (j : Fin N) (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t : ℝ ↦ F (Function.update x j t)) (coordPartialC j F x) (x j) := by
  rw [coordPartialC_apply]
  exact (DifferentiableAt.comp (x j) (by simpa [Function.update_eq_self] using hF)
    (differentiable_update_coord x j (x j))).hasDerivAt

private lemma contDiff_one_cpC {N : ℕ} (j : Fin N) {F : (Fin N → ℝ) → ℂ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (coordPartialC j F) := by
  rw [show coordPartialC j F = fun x ↦ fderiv ℝ F x (Pi.single j (1 : ℝ)) from funext fun x ↦ by
    have hupd : HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) := by
      rw [show Function.update x j = fun t : ℝ ↦ x + (t - x j) • Pi.single j (1 : ℝ) from
        funext fun t ↦ funext fun i ↦ by by_cases hi : i = j <;> simp [hi]]
      simpa using (hasDerivAt_const (x j) x).fun_add
        (((hasDerivAt_id (x j)).sub_const (x j)).smul_const (Pi.single j (1 : ℝ)))
    have hfd : HasFDerivAt F (fderiv ℝ F x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]; exact (hF.differentiable two_ne_zero x).hasFDerivAt
    rw [coordPartialC_apply]; exact (hfd.comp_hasDerivAt (x j) hupd).deriv]
  exact (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

/-! ### 1. Bridge to `ProbabilityTheory.fokkerPlanckOperator` -/

/-- Identification of `paperFokkerPlanckOp` with `ProbabilityTheory.fokkerPlanckOperator` for
reversed drift `-b` and constant isotropic diffusion `(2 / β) • 1`. -/
theorem paperFokkerPlanckOp_eq_fokkerPlanckOperator {N : ℕ} (β : ℝ)
    (b : (Fin N → ℝ) → Fin N → ℝ) (P : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    paperFokkerPlanckOp β b P x =
      ProbabilityTheory.fokkerPlanckOperator (fun y j ↦ -b y j)
        (fun _ ↦ (2 / β) • (1 : Matrix (Fin N) (Fin N) ℝ)) P x := by
  rw [paperFokkerPlanckOp_apply, show (fun _ : Fin N → ℝ ↦ (2 / β) • (1 : Matrix (Fin N) (Fin N)
      ℝ)) = fun _ ↦ Matrix.diagonal (fun _ ↦ 2 / β) from funext fun _ ↦ by
        ext i j; by_cases hij : i = j <;> simp [hij], fokkerPlanckOperator_diagonal]
  simp_rw [show ∀ j y, -b y j * P y = -(b y j * P y) from fun _ _ ↦ by ring,
    coordPartial_neg_at, show ∀ j, coordPartial j (fun y ↦ (2 / β) * P y) = fun y ↦ (2 / β) *
      coordPartial j P y from fun j ↦ funext (coordPartial_const_mul_at j (2 / β) P),
    coordPartial_const_mul_at, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 2. Stationary Gibbs Solution and Dyson Log-Gas -/

/-- Local stationarity of the Boltzmann–Gibbs density $P(x) = C \exp(-\beta H(x))$ for the
gradient-drift Fokker–Planck operator on any open set $U$ where $H$ is $C^2$. -/
theorem gibbsDensity_stationary_fokkerPlanck_on {N : ℕ} {β : ℝ} (hβ : β ≠ 0) (C : ℝ)
    {H : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U)
    {x : Fin N → ℝ} (hx : x ∈ U) :
    let P : (Fin N → ℝ) → ℝ := fun y ↦ C * Real.exp (-β * H y)
    paperFokkerPlanckOp β (fun y j ↦ coordPartial j H y) P x = 0 := by
  intro P
  have hH_at : ∀ y ∈ U, ContDiffAt ℝ 2 H y := fun y hy ↦ hH.contDiffAt (hU.mem_nhds hy)
  have hP_at : ContDiffAt ℝ 2 P x := contDiffAt_const.mul
    (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (hH_at x hx)))
  have hflux : ∀ y ∈ U, ∀ j : Fin N,
      (1 / β) * coordPartial j P y + coordPartial j H y * P y = 0 := fun y hy j ↦ by
    rw [show P = fun z ↦ C * Real.exp (-(β * H z)) from funext fun z ↦ by simp [P],
      coordPartial_const_mul_exp_neg_at j C ((coordPartial_diffAt_upd j
        ((hH_at y hy).differentiableAt two_ne_zero)).const_mul β), coordPartial_const_mul_at]
    field_simp [hβ]; ring
  rw [paperFokkerPlanckOp_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← coordPartial_const_mul_at j (1 / β) (coordPartial j P) x, ← coordPartial_add_at j
    ((coordPartial_diffAt_upd j ((contDiffAt_cp j hP_at).differentiableAt one_ne_zero)).const_mul
      (1 / β)) ((coordPartial_diffAt_upd j ((contDiffAt_cp j (hH_at x hx)).differentiableAt
      one_ne_zero)).mul (coordPartial_diffAt_upd j (hP_at.differentiableAt two_ne_zero)))]
  exact coordPartial_eq_zero_of_eqOn_zero j hU (fun y hy ↦ hflux y hy j) hx

/-- Stationary Gibbs solution: for $\beta \ne 0$, $C \in \mathbb{R}$, and $H \in C^2$,
$P(x) = C \exp(-\beta H(x))$ satisfies $\mathcal{L}_{\mathrm{FP}} P = 0$ with $b = \nabla H$. -/
theorem gibbsDensity_stationary_fokkerPlanck {N : ℕ} {β : ℝ} (hβ : β ≠ 0) (C : ℝ)
    {H : (Fin N → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) (x : Fin N → ℝ) :
    let P : (Fin N → ℝ) → ℝ := fun y ↦ C * Real.exp (-β * H y)
    paperFokkerPlanckOp β (fun y j ↦ coordPartial j H y) P x = 0 :=
  gibbsDensity_stationary_fokkerPlanck_on hβ C isOpen_univ hH.contDiffOn (Set.mem_univ x)

private lemma contDiffAt_log_abs_sub {N : ℕ} (i j : Fin N) {x : Fin N → ℝ} (hne : x i ≠ x j) :
    ContDiffAt ℝ 2 (fun y : Fin N → ℝ ↦ Real.log |y i - y j|) x := by
  have aux : ∀ {u : (Fin N → ℝ) → ℝ}, ContDiff ℝ 2 u → 0 < u x →
      (∀ y, |y i - y j| = |u y|) → ContDiffAt ℝ 2 (fun y ↦ Real.log |y i - y j|) x :=
    fun hu hp heq ↦ (((Real.contDiffAt_log (n := 2)).mpr hp.ne').comp x
      hu.contDiffAt).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const hu.continuous).mem_nhds hp)
        fun y hy ↦ by dsimp only at hy ⊢; rw [heq y, abs_of_pos hy]; rfl)
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
  · exact aux ((contDiff_apply ℝ (fun _ ↦ ℝ) j).sub (contDiff_apply ℝ (fun _ ↦ ℝ) i))
      (sub_pos.mpr (sub_neg.mp hlt)) fun y ↦ abs_sub_comm (y i) (y j)
  · exact aux ((contDiff_apply ℝ (fun _ ↦ ℝ) i).sub (contDiff_apply ℝ (fun _ ↦ ℝ) j))
      hgt fun _ ↦ rfl

/-- Dyson log-gas specialization of the stationary Fokker–Planck theorem on the open locus of
distinct eigenvalues $\{x \in \mathbb{R}^N \mid \forall i \ne j,\, x_i \ne x_j\}$. -/
theorem dysonLogGas_stationary_fokkerPlanck {N : ℕ} {β : ℝ} (hβ : β ≠ 0) (C : ℝ)
    {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V) {x : Fin N → ℝ}
    (hx : x ∈ {y : Fin N → ℝ | ∀ i j : Fin N, i ≠ j → y i ≠ y j}) :
    let H := dysonLogGasPotential V
    let P : (Fin N → ℝ) → ℝ := fun y ↦ C * Real.exp (-β * H y)
    paperFokkerPlanckOp β (fun y j ↦ coordPartial j H y) P x = 0 := by
  let U : Set (Fin N → ℝ) := {y : Fin N → ℝ | ∀ i j : Fin N, i ≠ j → y i ≠ y j}
  have hU : IsOpen U := by
    rw [show U = ⋂ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
      {y : Fin N → ℝ | y p.1 - y p.2 ≠ 0} from by ext y; simp [U, sub_ne_zero]]
    exact isOpen_biInter_finset fun p _ ↦
      isOpen_ne.preimage ((continuous_apply p.1).sub (continuous_apply p.2))
  refine gibbsDensity_stationary_fokkerPlanck_on hβ C hU (fun y hy ↦ ?_) hx
  rw [dysonLogGasPotential_def]
  exact ((ContDiffAt.sum (ι := Fin N) fun i _ ↦ (hV.comp
      (contDiff_apply ℝ (fun _ ↦ ℝ) i)).contDiffAt (x := y)).sub (ContDiffAt.sum fun p hp ↦
    contDiffAt_log_abs_sub p.1 p.2 (hy p.1 p.2 (Finset.mem_filter.mp hp).2.ne)
      (x := y))).contDiffWithinAt

private lemma cp_const_mul_exp_mul {N : ℕ} (j : Fin N) (x₀ : Fin N → ℝ) (C : ℝ)
    (f : (Fin N → ℝ) → ℝ) (u v : ℝ → ℝ) {s : Set ℝ} {t₀ u' v' : ℝ} (hs : s ∈ 𝓝 t₀)
    (heq : ∀ t ∈ s, f (Function.update x₀ j t) = C * Real.exp (u t) * v t)
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) :
    coordPartial j f (Function.update x₀ j t₀) = C * Real.exp (u t₀) * (u' * v t₀ + v') := by
  rw [cp_upd_self, deriv_eq_of_mem_nhds hs heq ((hu.exp.const_mul C).fun_mul hv)]; ring

/-- Counterexample ($N = 2$, $\beta = 2$, $V(u) = u^2/2$, $x = ![0, 1]$, $C \ne 0$): literal
`literalPaperTrH` fails the stationary Fokker–Planck equation for Dyson log-gas drift. -/
theorem literalPaperTrH_erratum {C : ℝ} (hC : C ≠ 0) :
    let V : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let H := dysonLogGasPotential V
    let P_lit : (Fin 2 → ℝ) → ℝ := fun y ↦ C * Real.exp (-2 * literalPaperTrH 2 V y)
    paperFokkerPlanckOp 2 (fun y j ↦ coordPartial j H y) P_lit ![0, 1] ≠ 0 := by
  intro V H P_lit
  let x₀ : Fin 2 → ℝ := ![0, 1]
  have hflt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  have hupd0 (t : ℝ) : Function.update x₀ 0 t = ![t, 1] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hupd1 (t : ℝ) : Function.update x₀ 1 t = ![0, t] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hP_ab (a b : ℝ) (hab : a < b) :
      P_lit ![a, b] = C * Real.exp (a ^ 2 + b ^ 2) * (b - a) ^ 4 := by
    have hlit : literalPaperTrH 2 V ![a, b] = -(a ^ 2 + b ^ 2) / 2 - 2 * Real.log (b - a) := by
      rw [literalPaperTrH_apply, hflt, Finset.sum_singleton, Fin.sum_univ_two]
      simp [V, (abs_of_neg (sub_neg.mpr hab)).trans (neg_sub _ _)]; ring
    simp only [P_lit, hlit]
    rw [show -2 * (-(a ^ 2 + b ^ 2) / 2 - 2 * Real.log (b - a)) =
        (a ^ 2 + b ^ 2) + ((4 : ℕ) : ℝ) * Real.log (b - a) by norm_num; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hab)]; ring
  have hH_ab (a b : ℝ) (hab : a < b) :
      H ![a, b] = (a ^ 2 + b ^ 2) / 2 - Real.log (b - a) := by
    rw [show H = dysonLogGasPotential V from rfl, dysonLogGasPotential_apply, hflt,
      Finset.sum_singleton, Fin.sum_univ_two]
    simp [V, (abs_of_neg (sub_neg.mpr hab)).trans (neg_sub _ _)]; ring
  have hP0 (t : ℝ) (ht : t ∈ Iio (1 : ℝ)) : P_lit (Function.update x₀ 0 t) =
      C * Real.exp (t ^ 2 + 1) * (1 - t) ^ 4 := by rw [hupd0, hP_ab t 1 ht, one_pow]
  have hP1 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : P_lit (Function.update x₀ 1 t) =
      C * Real.exp (t ^ 2) * t ^ 4 := by rw [hupd1, hP_ab 0 t ht]; simp
  have h1sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have eval0 : ∀ (f : (Fin 2 → ℝ) → ℝ) (v : ℝ → ℝ) {t₀ v' : ℝ}, t₀ ∈ Iio (1 : ℝ) →
      (∀ s ∈ Iio (1 : ℝ), f (Function.update x₀ 0 s) = C * Real.exp (s ^ 2 + 1) * v s) →
      HasDerivAt v v' t₀ → coordPartial 0 f (Function.update x₀ 0 t₀) =
        C * Real.exp (t₀ ^ 2 + 1) * (2 * t₀ * v t₀ + v') := fun f v {t₀ _} ht heq hv ↦
    cp_const_mul_exp_mul 0 x₀ C f (fun s ↦ s ^ 2 + 1) v (isOpen_Iio.mem_nhds ht) heq
      (by simpa using (hasDerivAt_pow 2 t₀).add_const (1 : ℝ)) hv
  have eval1 : ∀ (f : (Fin 2 → ℝ) → ℝ) (v : ℝ → ℝ) {t₀ v' : ℝ}, t₀ ∈ Ioi (0 : ℝ) →
      (∀ s ∈ Ioi (0 : ℝ), f (Function.update x₀ 1 s) = C * Real.exp (s ^ 2) * v s) →
      HasDerivAt v v' t₀ → coordPartial 1 f (Function.update x₀ 1 t₀) =
        C * Real.exp (t₀ ^ 2) * (2 * t₀ * v t₀ + v') := fun f v {t₀ _} ht heq hv ↦
    cp_const_mul_exp_mul 1 x₀ C f (fun s ↦ s ^ 2) v (isOpen_Ioi.mem_nhds ht) heq
      (by simpa using hasDerivAt_pow 2 t₀) hv
  have hdP0 (t : ℝ) (ht : t ∈ Iio (1 : ℝ)) : coordPartial 0 P_lit (Function.update x₀ 0 t) =
      C * Real.exp (t ^ 2 + 1) * (2 * t * (1 - t) ^ 4 - 4 * (1 - t) ^ 3) := by
    rw [eval0 P_lit (fun s ↦ (1 - s) ^ 4) ht hP0 ((h1sub t).pow 4)]
    simp only [Nat.reduceSub]; ring
  have hdP1 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : coordPartial 1 P_lit (Function.update x₀ 1 t) =
      C * Real.exp (t ^ 2) * (2 * t ^ 5 + 4 * t ^ 3) := by
    rw [eval1 P_lit _ ht hP1 (by simpa using hasDerivAt_pow 4 t)]; ring
  have hdH0 (t : ℝ) (ht : t ∈ Iio (1 : ℝ)) :
      coordPartial 0 H (Function.update x₀ 0 t) = t + 1 / (1 - t) := by
    rw [cp_upd_self, deriv_eq_of_mem_nhds (isOpen_Iio.mem_nhds ht)
      (fun s hs ↦ by rw [hupd0, hH_ab s 1 hs, one_pow])
      ((((hasDerivAt_pow 2 t).add_const 1).div_const 2).fun_sub
        ((h1sub t).log (sub_pos.mpr ht).ne'))]; norm_num; ring
  have hdH1 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      coordPartial 1 H (Function.update x₀ 1 t) = t - 1 / t := by
    rw [cp_upd_self, deriv_eq_of_mem_nhds (isOpen_Ioi.mem_nhds ht)
      (fun s hs ↦ by rw [hupd1, hH_ab 0 s hs, zero_pow two_ne_zero, zero_add, sub_zero])
      (((hasDerivAt_pow 2 t).div_const 2).fun_sub (Real.hasDerivAt_log (mem_Ioi.mp ht).ne'))]
    norm_num
  have hx0 : Function.update x₀ 0 0 = x₀ := by simp [x₀]
  have hx1 : Function.update x₀ 1 1 = x₀ := by simp [x₀]
  have h2P0 : coordPartial 0 (coordPartial 0 P_lit) x₀ = 14 * C * Real.exp 1 := by
    rw [← hx0, eval0 (coordPartial 0 P_lit) _ zero_lt_one hdP0
      ((((hasDerivAt_id' 0).const_mul 2).fun_mul ((h1sub 0).pow 4)).fun_sub
        (((h1sub 0).pow 3).const_mul 4))]; norm_num; ring
  have h2P1 : coordPartial 1 (coordPartial 1 P_lit) x₀ = 34 * C * Real.exp 1 := by
    rw [← hx1, eval1 (coordPartial 1 P_lit) _ zero_lt_one hdP1 (((hasDerivAt_pow 5 1).const_mul
      2).fun_add ((hasDerivAt_pow 3 1).const_mul 4))]; norm_num; ring
  have hbP0 : coordPartial 0 (fun y ↦ coordPartial 0 H y * P_lit y) x₀ = -2 * C * Real.exp 1 := by
    rw [← hx0, eval0 (fun y ↦ coordPartial 0 H y * P_lit y)
      (fun s ↦ s * (1 - s) ^ 4 + (1 - s) ^ 3) zero_lt_one
      (fun s hs ↦ by rw [hdH0 s hs, hP0 s hs]; field_simp [(sub_pos.mpr hs).ne'])
      (((hasDerivAt_id' 0).fun_mul ((h1sub 0).pow 4)).fun_add ((h1sub 0).pow 3))]; norm_num; ring
  have hbP1 : coordPartial 1 (fun y ↦ coordPartial 1 H y * P_lit y) x₀ = 2 * C * Real.exp 1 := by
    rw [← hx1, eval1 (fun y ↦ coordPartial 1 H y * P_lit y) _ zero_lt_one
      (fun s hs ↦ by rw [hdH1 s hs, hP1 s hs]; field_simp [(mem_Ioi.mp hs).ne'])
      ((hasDerivAt_pow 5 (1 : ℝ)).fun_sub (hasDerivAt_pow 3 (1 : ℝ)))]; norm_num; ring
  change paperFokkerPlanckOp 2 (fun y j ↦ coordPartial j H y) P_lit x₀ ≠ 0
  rw [paperFokkerPlanckOp_apply, Fin.sum_univ_two, h2P0, h2P1, hbP0, hbP1,
    show (1 / 2 : ℝ) * (14 * C * Real.exp 1) + -2 * C * Real.exp 1 +
      ((1 / 2 : ℝ) * (34 * C * Real.exp 1) + 2 * C * Real.exp 1) = 24 * C * Real.exp 1 by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hC) (Real.exp_pos 1).ne'

/-! ### 3. Conjugation to Schrödinger and Weighted-$L^2$ Symmetry -/

private lemma paperFokkerPlanckOpC_conjugation {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : (Fin N → ℝ) → ℝ} (hH : ContDiff ℝ 2 H)
    {ψ : (Fin N → ℝ) → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : Fin N → ℝ) :
    let P₀ : (Fin N → ℝ) → ℂ := fun y ↦ Complex.exp (-(((β / 2 : ℝ) * H y : ℝ) : ℂ)) * ψ y
    paperFokkerPlanckOpC (β : ℂ) (fun y j ↦ (coordPartial j H y : ℂ)) P₀ x =
      Complex.exp (-(((β / 2 : ℝ) * H x : ℝ) : ℂ)) * (∑ j : Fin N,
        (1 / (β : ℂ)) * coordPartialC j (coordPartialC j ψ) x +
          (schrodingerPotentialFromDrift β H x : ℂ) * ψ x) := by
  intro P₀
  let Ef : (Fin N → ℝ) → ℂ := fun y ↦ Complex.exp (-(((β / 2 : ℝ) * H y : ℝ) : ℂ))
  have hEf (j : Fin N) (y : Fin N → ℝ) : HasDerivAt (fun s : ℝ ↦ Ef (Function.update y j s))
      (Ef y * (-(((β / 2 : ℝ) : ℂ) * (coordPartial j H y : ℂ)))) (y j) := by
    rw [show (fun s : ℝ ↦ Ef (Function.update y j s)) = fun s ↦ Complex.exp (-(((β / 2 : ℝ) :
        ℂ) * (H (Function.update y j s) : ℂ))) from funext fun _ ↦ by
      dsimp only [Ef]; push_cast; rfl]
    convert (((hasDerivAt_ofReal_comp (hasDerivAt_upd_cp j (hH.differentiable two_ne_zero y))
      ).const_mul ((β / 2 : ℝ) : ℂ)).fun_neg).cexp using 1
    dsimp only [Ef]; rw [Function.update_eq_self]; push_cast; ring
  have hdP₀ (j : Fin N) (y : Fin N → ℝ) : coordPartialC j P₀ y =
      Ef y * (coordPartialC j ψ y - ((β / 2 : ℝ) : ℂ) * (coordPartial j H y : ℂ) * ψ y) := by
    rw [coordPartialC_apply, ((hEf j y).fun_mul (hasDerivAt_upd_cpC j
      (hψ.differentiable two_ne_zero y))).deriv, Function.update_eq_self]; ring
  have hterm (j : Fin N) : (1 / (β : ℂ)) * coordPartialC j (coordPartialC j P₀) x +
        coordPartialC j (fun y ↦ (coordPartial j H y : ℂ) * P₀ y) x =
      Ef x * ((1 / (β : ℂ)) * coordPartialC j (coordPartialC j ψ) x + (((1 / 2 : ℝ) *
        coordPartial j (coordPartial j H) x - (β / 4) * (coordPartial j H x) ^ 2 : ℝ) : ℂ) *
        ψ x) := by
    have hd2 := hasDerivAt_ofReal_comp
      (hasDerivAt_upd_cp j ((contDiff_one_cp j hH).differentiable one_ne_zero x))
    have hdψ := hasDerivAt_upd_cpC j (hψ.differentiable two_ne_zero x)
    have hm := (hEf j x).fun_mul ((hasDerivAt_upd_cpC j
      ((contDiff_one_cpC j hψ).differentiable one_ne_zero x)).fun_sub
      ((hd2.const_mul ((β / 2 : ℝ) : ℂ)).fun_mul hdψ))
    rw [coordPartialC_apply (F := fun y ↦ (coordPartial j H y : ℂ) * P₀ y),
      (hd2.fun_mul ((hEf j x).fun_mul hdψ)).deriv, show coordPartialC j P₀ = fun y ↦ Ef y *
        (coordPartialC j ψ y - ((β / 2 : ℝ) : ℂ) * (coordPartial j H y : ℂ) * ψ y) from
        funext (hdP₀ j), coordPartialC_apply, hm.deriv]
    simp only [Function.update_eq_self, Ef]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hβ]; ring
  rw [paperFokkerPlanckOpC_apply, schrodingerPotentialFromDrift_apply,
    Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul]; dsimp only [Ef]; push_cast; ring

/-- Conjugation of `paperFokkerPlanckOp` with gradient drift $b_j = \partial_j H$ by
$P_0(x) = N_0 \exp(-\frac{\beta}{2} H(x) + \frac{E}{2} t)\,\psi(x)$ to Schrödinger form. -/
theorem fokkerPlanck_conjugation_schrodinger {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (N₀ E t : ℝ) {H ψ : (Fin N → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) (hψ : ContDiff ℝ 2 ψ)
    (x : Fin N → ℝ) :
    let P₀ : (Fin N → ℝ) → ℝ := fun y ↦ N₀ * Real.exp (-(β / 2) * H y + (E / 2) * t) * ψ y
    (E / 2) * P₀ x - paperFokkerPlanckOp β (fun y j ↦ coordPartial j H y) P₀ x =
      N₀ * Real.exp (-(β / 2) * H x + (E / 2) * t) * ((E / 2) * ψ x - (∑ j : Fin N,
        (1 / β) * coordPartial j (coordPartial j ψ) x +
          schrodingerPotentialFromDrift β H x * ψ x)) := by
  intro P₀
  let Ef : (Fin N → ℝ) → ℝ := fun y ↦ N₀ * Real.exp (-(β / 2) * H y + (E / 2) * t)
  have hEf (j : Fin N) (y : Fin N → ℝ) : HasDerivAt (fun s : ℝ ↦ Ef (Function.update y j s))
      (Ef y * (-(β / 2) * coordPartial j H y)) (y j) := by
    convert (((hasDerivAt_upd_cp j (hH.differentiable two_ne_zero y)).const_mul
      (-(β / 2))).add_const ((E / 2) * t)).exp.const_mul N₀ using 1
    dsimp only [Ef]; rw [Function.update_eq_self]; ring
  have hdP₀ (j : Fin N) (y : Fin N → ℝ) : coordPartial j P₀ y =
      Ef y * (coordPartial j ψ y - (β / 2) * coordPartial j H y * ψ y) := by
    rw [coordPartial_eq_deriv_update, ((hEf j y).fun_mul (hasDerivAt_upd_cp j
      (hψ.differentiable two_ne_zero y))).deriv, Function.update_eq_self]; ring
  have hterm (j : Fin N) : (1 / β) * coordPartial j (coordPartial j P₀) x +
        coordPartial j (fun y ↦ coordPartial j H y * P₀ y) x =
      Ef x * ((1 / β) * coordPartial j (coordPartial j ψ) x + ((1 / 2 : ℝ) *
        coordPartial j (coordPartial j H) x - (β / 4) * (coordPartial j H x) ^ 2) * ψ x) := by
    have hd2 := hasDerivAt_upd_cp j ((contDiff_one_cp j hH).differentiable one_ne_zero x)
    have hdψ := hasDerivAt_upd_cp j (hψ.differentiable two_ne_zero x)
    have hm := (hEf j x).fun_mul ((hasDerivAt_upd_cp j
      ((contDiff_one_cp j hψ).differentiable one_ne_zero x)).fun_sub
      ((hd2.const_mul (β / 2)).fun_mul hdψ))
    rw [coordPartial_eq_deriv_update (F := fun y ↦ coordPartial j H y * P₀ y),
      (hd2.fun_mul ((hEf j x).fun_mul hdψ)).deriv, show coordPartial j P₀ = fun y ↦ Ef y *
        (coordPartial j ψ y - (β / 2) * coordPartial j H y * ψ y) from funext (hdP₀ j),
      coordPartial_eq_deriv_update, hm.deriv]
    simp only [Function.update_eq_self, Ef]; field_simp [hβ]; ring
  rw [paperFokkerPlanckOp_apply, schrodingerPotentialFromDrift_apply,
    Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul]; dsimp only [P₀, Ef]; ring

private lemma integrable_csL {N : ℕ} {u A : (Fin N → ℝ) → ℝ} (hu : Continuous u)
    (hus : HasCompactSupport u) (hA : Continuous A) : Integrable (fun x ↦ u x * A x) volume :=
  (hu.mul hA).integrable_of_hasCompactSupport hus.mul_right

private lemma integrable_csR {N : ℕ} {u A : (Fin N → ℝ) → ℝ} (hu : Continuous u)
    (hA : Continuous A) (hAs : HasCompactSupport A) : Integrable (fun x ↦ u x * A x) volume :=
  (hu.mul hA).integrable_of_hasCompactSupport hAs.mul_left

private lemma integral_cp_mul_mul_cs {N : ℕ} (j : Fin N)
    {F g w : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (hF_cs : HasCompactSupport F)
    (hg : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g) (hw : ContDiff ℝ 1 w) :
    (∫ x, coordPartial j F x * (g x * w x)) =
      -(∫ x, F x * coordPartial j g x * w x) - (∫ x, coordPartial j w x * (g x * F x)) := by
  have hgw : ContDiff ℝ 1 (fun x ↦ g x * w x) := hg.mul hw
  have h_ae : (fun x ↦ F x * coordPartial j (fun y ↦ g y * w y) x) =
      fun x ↦ F x * coordPartial j g x * w x + coordPartial j w x * (g x * F x) :=
    funext fun x ↦ by
      rw [coordPartial_mul j (hg.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x)]
      ring
  rw [integral_coordPartial_mul_eq_neg j (hF.differentiable one_ne_zero)
      (hgw.differentiable one_ne_zero) (integrable_csL hF.continuous hF_cs hgw.continuous)
      (integrable_csL (continuous_cp j hF) (hasCompactSupport_cp j hF_cs) hgw.continuous)
      (integrable_csL hF.continuous hF_cs (continuous_cp j hgw)), h_ae,
    integral_add (integrable_csL (hF.continuous.fun_mul (continuous_cp j hg))
      hF_cs.mul_right hw.continuous) (integrable_csR (continuous_cp j hw)
      (hg.continuous.fun_mul hF.continuous) hg_cs.mul_right)]; ring

private lemma integral_fp_mul_mul {N : ℕ} (β : ℝ) {b : (Fin N → ℝ) → Fin N → ℝ}
    (hb : ContDiff ℝ 1 b) {w : (Fin N → ℝ) → ℝ} (hw : ContDiff ℝ 1 w)
    {f g : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hf_supp : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) :
    (∫ x, paperFokkerPlanckOp β b f x * g x * w x) =
      ∑ j : Fin N, (-(1 / β) * (∫ x, coordPartial j f x * coordPartial j g x * w x) -
        (1 / β) * (∫ x, coordPartial j w x * (g x * coordPartial j f x)) -
        (∫ x, b x j * w x * (f x * coordPartial j g x)) -
        (∫ x, b x j * coordPartial j w x * (f x * g x))) := by
  have hf1 := hf.of_le one_le_two; have hg1 := hg.of_le one_le_two; have hgw := hg1.mul hw
  have hbj (j : Fin N) : ContDiff ℝ 1 (fun y ↦ b y j) := (contDiff_apply ℝ (fun _ ↦ ℝ) j).comp hb
  have hint1 (j : Fin N) : Integrable (fun x ↦
      (1 / β) * (coordPartial j (coordPartial j f) x * (g x * w x))) volume :=
    (integrable_csR (continuous_cp j (contDiff_one_cp j hf))
      hgw.continuous hg_supp.mul_right).const_mul _
  have hint2 (j : Fin N) : Integrable (fun x ↦
      coordPartial j (fun y ↦ b y j * f y) x * (g x * w x)) volume :=
    integrable_csR (continuous_cp j ((hbj j).mul hf1)) hgw.continuous hg_supp.mul_right
  rw [show (fun x ↦ paperFokkerPlanckOp β b f x * g x * w x) = fun x ↦ ∑ j : Fin N,
      ((1 / β) * (coordPartial j (coordPartial j f) x * (g x * w x)) +
        coordPartial j (fun y ↦ b y j * f y) x * (g x * w x)) from funext fun x ↦ by
      rw [paperFokkerPlanckOp_apply, mul_assoc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun j _ ↦ show Integrable (fun x ↦
        (1 / β) * (coordPartial j (coordPartial j f) x * (g x * w x)) +
          coordPartial j (fun y ↦ b y j * f y) x * (g x * w x)) volume from
      (hint1 j).add (hint2 j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (hint1 j) (hint2 j), integral_const_mul,
    integral_cp_mul_mul_cs j (contDiff_one_cp j hf) (hasCompactSupport_cp j hf_supp)
      hg1 hg_supp hw,
    integral_cp_mul_mul_cs j ((hbj j).mul hf1) hf_supp.mul_left hg1 hg_supp hw,
    show (∫ x, b x j * f x * coordPartial j g x * w x) = ∫ x, b x j * w x *
      (f x * coordPartial j g x) from integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    show (∫ x, coordPartial j w x * (g x * (b x j * f x))) = ∫ x, b x j * coordPartial j w x *
      (f x * g x) from integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]; ring

private lemma integral_diff_mul_sub {N : ℕ} {u v A B : (Fin N → ℝ) → ℝ}
    (h1 : Integrable (fun x ↦ u x * A x) volume) (h2 : Integrable (fun x ↦ u x * B x) volume)
    (h3 : Integrable (fun x ↦ v x * A x) volume) (h4 : Integrable (fun x ↦ v x * B x) volume) :
    (∫ x, (u x - v x) * (A x - B x)) =
      (∫ x, u x * A x) - (∫ x, u x * B x) - ((∫ x, v x * A x) - (∫ x, v x * B x)) := by
  have h12 : Integrable (fun x ↦ u x * A x - u x * B x) volume := h1.sub h2
  have h34 : Integrable (fun x ↦ v x * A x - v x * B x) volume := h3.sub h4
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4]

/-- Skew-symmetric part of `paperFokkerPlanckOp β b` in the weighted inner product
$\langle f, g \rangle_{L^2(w\,\mathrm{d}x)}$ for compactly supported $C^2$ test functions. -/
theorem paperFokkerPlanckOp_weighted_skew_symm_formula {N : ℕ} (β : ℝ)
    {b : (Fin N → ℝ) → Fin N → ℝ} (hb : ContDiff ℝ 1 b)
    {w : (Fin N → ℝ) → ℝ} (hw : ContDiff ℝ 1 w)
    {f g : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hf_supp : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) :
    (∫ x, paperFokkerPlanckOp β b f x * g x * w x) -
        (∫ x, f x * paperFokkerPlanckOp β b g x * w x) =
      ∑ j : Fin N, ∫ x, ((1 / β) * coordPartial j w x - b x j * w x) *
          (f x * coordPartial j g x - g x * coordPartial j f x) := by
  rw [show (∫ x, f x * paperFokkerPlanckOp β b g x * w x) =
      ∫ x, paperFokkerPlanckOp β b g x * f x * w x from
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    integral_fp_mul_mul β hb hw hf hf_supp hg hg_supp,
    integral_fp_mul_mul β hb hw hg hg_supp hf hf_supp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu := (continuous_cp j hw).const_mul (1 / β)
  have hv : Continuous (fun x ↦ b x j * w x) :=
    ((continuous_apply j).comp hb.continuous).fun_mul hw.continuous
  have hA : Continuous (fun x ↦ f x * coordPartial j g x) :=
    hf.continuous.fun_mul (continuous_cp j (hg.of_le one_le_two))
  have hB : Continuous (fun x ↦ g x * coordPartial j f x) :=
    hg.continuous.fun_mul (continuous_cp j (hf.of_le one_le_two))
  have hc (F : (Fin N → ℝ) → ℝ) : (∫ x, (1 / β) * coordPartial j w x * F x) =
      (1 / β) * (∫ x, coordPartial j w x * F x) := by
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [integral_diff_mul_sub (integrable_csR hu hA hf_supp.mul_right)
      (integrable_csR hu hB hg_supp.mul_right) (integrable_csR hv hA hf_supp.mul_right)
      (integrable_csR hv hB hg_supp.mul_right), hc, hc]
  simp_rw [mul_comm (coordPartial j f _) (coordPartial j g _), mul_comm (f _) (g _)]; ring

private lemma exists_bump_integral_mul_sq_ne_zero {N : ℕ} {v : (Fin N → ℝ) → ℝ}
    (hv : Continuous v) {x₀ : Fin N → ℝ} (hv_ne : v x₀ ≠ 0) :
    ∃ χ : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ ∫ x, v x * χ x ^ 2 ≠ 0 := by
  have hu_pos : 0 < v x₀ * v x₀ := mul_self_pos.mpr hv_ne
  obtain ⟨χ, hχ_sub, hχ_cs, hχ_cd, _, hχ_one⟩ := exists_contDiff_tsupport_subset (n := 2)
    ((isOpen_lt continuous_const (continuous_const.mul hv)).mem_nhds hu_pos)
  have h_cont : Continuous (fun x ↦ v x₀ * v x * χ x ^ 2) :=
    ((continuous_const : Continuous (fun _ ↦ v x₀)).mul hv).mul (hχ_cd.continuous.pow 2)
  have h_cs : HasCompactSupport (fun x ↦ v x₀ * v x * χ x ^ 2) := by
    simp_rw [sq]; exact hχ_cs.mul_right.mul_left
  refine ⟨χ, hχ_cd, hχ_cs, fun heq ↦ ((integral_pos_iff_support_of_nonneg (fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · exact mul_nonneg (hχ_sub hx).le (sq_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp)
    (h_cont.integrable_of_hasCompactSupport h_cs)).mpr (h_cont.isOpen_support.measure_pos volume
      ⟨x₀, by rw [Function.mem_support, hχ_one, one_pow, mul_one]; exact hu_pos.ne'⟩)).ne' ?_⟩
  rw [show (fun x ↦ v x₀ * v x * χ x ^ 2) = fun x ↦ v x₀ * (v x * χ x ^ 2) from
    funext fun _ ↦ by ring, integral_const_mul, heq, mul_zero]

/-- Weighted-$L^2$ symmetry iff gradient drift: for $\beta \ne 0$, $b \in C^1$, and positive
$w \in C^1$, `paperFokkerPlanckOp β b` is $L^2(w\,\mathrm{d}x)$-symmetric iff
$b = \frac{1}{\beta} \nabla(\ln w)$. -/
theorem fokkerPlanck_weighted_symm_iff_gradient {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {b : (Fin N → ℝ) → Fin N → ℝ} (hb : ContDiff ℝ 1 b)
    {w : (Fin N → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hw_pos : ∀ x, 0 < w x) :
    (∀ f g : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        ContDiff ℝ 2 g → HasCompactSupport g →
        ∫ x, paperFokkerPlanckOp β b f x * g x * w x =
          ∫ x, f x * paperFokkerPlanckOp β b g x * w x) ↔
      ∀ x : Fin N → ℝ, ∀ j : Fin N,
        b x j = (1 / β) * coordPartial j (fun y ↦ Real.log (w y)) x := by
  have hlog (x j) : b x j = (1 / β) * coordPartial j (fun y ↦ Real.log (w y)) x ↔
      (1 / β) * coordPartial j w x - b x j * w x = 0 := by
    rw [coordPartial_log_at j (coordPartial_diffAt_upd j (hw.differentiable one_ne_zero x))
      (hw_pos x).ne']
    exact ⟨fun h ↦ by rw [h]; field_simp [(hw_pos x).ne']; ring,
      fun h ↦ by field_simp [hβ, (hw_pos x).ne'] at h ⊢; linarith⟩
  constructor
  · intro hsym x₀ j; rw [hlog x₀ j]; by_contra hv_ne
    let v : (Fin N → ℝ) → ℝ := fun x ↦ (1 / β) * coordPartial j w x - b x j * w x
    have hv_cont : Continuous v := ((continuous_cp j hw).const_mul _).sub
      (((continuous_apply j).comp hb.continuous).fun_mul hw.continuous)
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_int⟩ := exists_bump_integral_mul_sq_ne_zero hv_cont hv_ne
    let g : (Fin N → ℝ) → ℝ := fun x ↦ (x j - x₀ j) * χ x
    have hg_cd : ContDiff ℝ 2 g := ((contDiff_apply ℝ (fun _ ↦ ℝ) j).sub contDiff_const).mul hχ_cd
    have hskew := paperFokkerPlanckOp_weighted_skew_symm_formula β hb hw hχ_cd hχ_cs hg_cd
      hχ_cs.mul_left
    rw [hsym χ g hχ_cd hχ_cs hg_cd hχ_cs.mul_left, sub_self] at hskew
    have hbr (k : Fin N) (x : Fin N → ℝ) :
        χ x * coordPartial k g x - g x * coordPartial k χ x = if k = j then χ x ^ 2 else 0 := by
      rw [show g = fun y ↦ (y j - x₀ j) * χ y from rfl, coordPartial_mul_at k
        (by by_cases hkj : j = k <;> simp [hkj])
        (coordPartial_diffAt_upd k (hχ_cd.differentiable two_ne_zero x)),
        coordPartial_eq_deriv_update]
      by_cases hkj : k = j <;> simp [hkj, Ne.symm] <;> ring
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        simp_rw [hbr k, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), mul_zero, integral_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hskew
    exact hχ_int ((integral_congr_ae (ae_of_all _ fun x ↦ by
      change v x * (χ x * coordPartial j g x - g x * coordPartial j χ x) = v x * χ x ^ 2
      simp [hbr j x])).symm.trans hskew.symm)
  · intro hgrad f g hf hf_supp hg hg_supp
    have hskew := paperFokkerPlanckOp_weighted_skew_symm_formula β hb hw hf hf_supp hg hg_supp
    simp_rw [fun j x ↦ (hlog x j).mp (hgrad x j), zero_mul, integral_zero] at hskew
    exact sub_eq_zero.mp (by simpa using hskew)

/-- Exponential-weight specialization ($w(x) = \exp(\beta H(x))$): `paperFokkerPlanckOp β b` is
$L^2(w\,\mathrm{d}x)$-symmetric iff $b_j = \partial_j H$. -/
theorem fokkerPlanck_exp_weighted_symm_iff_gradient {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {b : (Fin N → ℝ) → Fin N → ℝ} (hb : ContDiff ℝ 1 b)
    {H : (Fin N → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    (∀ f g : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        ContDiff ℝ 2 g → HasCompactSupport g →
        ∫ x, paperFokkerPlanckOp β b f x * g x * Real.exp (β * H x) =
          ∫ x, f x * paperFokkerPlanckOp β b g x * Real.exp (β * H x)) ↔
      ∀ x : Fin N → ℝ, ∀ j : Fin N, b x j = coordPartial j H x := by
  rw [fokkerPlanck_weighted_symm_iff_gradient hβ hb (w := fun x ↦ Real.exp (β * H x))
    (Real.contDiff_exp.comp (contDiff_const.mul hH)) (fun _ ↦ Real.exp_pos _)]
  simp_rw [Real.log_exp, coordPartial_const_mul_at, ← mul_assoc, one_div_mul_cancel hβ, one_mul]

/-- Unweighted-$L^2$ symmetry specialization ($w \equiv 1$): `paperFokkerPlanckOp β b` is
symmetric in unweighted $L^2(\mathbb{R}^N)$ if and only if the drift $b$ vanishes identically. -/
theorem fokkerPlanck_unweighted_symm_iff_zero {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {b : (Fin N → ℝ) → Fin N → ℝ} (hb : ContDiff ℝ 1 b) :
    (∀ f g : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        ContDiff ℝ 2 g → HasCompactSupport g →
        ∫ x, paperFokkerPlanckOp β b f x * g x = ∫ x, f x * paperFokkerPlanckOp β b g x) ↔
      ∀ x : Fin N → ℝ, ∀ j : Fin N, b x j = 0 := by
  simpa [Real.log_one, coordPartial_const] using
    fokkerPlanck_weighted_symm_iff_gradient hβ hb (w := fun _ ↦ (1 : ℝ)) contDiff_const
      (fun _ ↦ zero_lt_one)

/-- Witness that $b = \nabla H$ for $H(x) = \frac{1}{2} \sum_i x_i^2$ fails unweighted-$L^2$
symmetry for every $N \ge 1$ and $\beta \ne 0$. -/
theorem fokkerPlanck_unweighted_not_symm_witness {N : ℕ} [NeZero N] {β : ℝ} (hβ : β ≠ 0) :
    let H : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i : Fin N, x i ^ 2 / 2
    let b : (Fin N → ℝ) → Fin N → ℝ := fun x j ↦ coordPartial j H x
    ∃ f g : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∫ x, paperFokkerPlanckOp β b f x * g x ≠ ∫ x, f x * paperFokkerPlanckOp β b g x := by
  intro H b
  have hb_eq : b = fun x j ↦ x j := funext fun x ↦ funext fun j ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, Function.update x j t i ^ 2 / 2)
        (x j) (x j) := by
      convert HasDerivAt.fun_sum fun i _ ↦ (by
        by_cases hij : i = j
        · subst hij; simpa using (hasDerivAt_pow 2 (x i)).div_const 2
        · simp [hij, hasDerivAt_const] : HasDerivAt (fun t ↦ Function.update x j t i ^ 2 / 2)
          (if i = j then x j else 0) (x j)) using 1; simp
    simpa [b, H, coordPartial_eq_deriv_update] using hd.deriv
  by_contra hnot; push Not at hnot
  have hzero : b (fun _ ↦ 1) 0 = 0 :=
    (fokkerPlanck_unweighted_symm_iff_zero hβ (hb_eq ▸ contDiff_id)).mp hnot (fun _ ↦ 1) 0
  rw [hb_eq] at hzero; exact one_ne_zero hzero

/-! ### 4. Corollary 1 Disproof and True Wick-Rotation Reduction -/

/-- Refutation of $\beta = -2i$, $\partial H = i \mathcal{W}$ on the 1D harmonic oscillator
($N = 1$, $\mathcal{W}(x) = x$, $E = 1$, $\psi(x) = e^{-x^2/2}$): the real harmonic oscillator
equation holds, whereas the conjugated potential is $-i(x^2-1)/2$ and the real $V, E/2$ fail. -/
theorem literal_corollary1_refuted :
    let β : ℂ := -2 * Complex.I
    let W : (Fin 1 → ℝ) → ℂ := fun x ↦ (x 0 : ℂ)
    let H : (Fin 1 → ℝ) → ℂ := fun x ↦ Complex.I * ((x 0 : ℂ) ^ 2 / 2)
    let ψ₁ : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) ^ 2 / 2))
    let ψ : (Fin 1 → ℝ) → ℂ := fun x ↦ ψ₁ (x 0)
    let E : ℂ := 1
    (∀ u : ℝ, schrodingerOp 1 1 (fun r ↦ (r : ℂ) ^ 2 / 2) (1 / 2) ψ₁ u = 0) ∧
    (∀ x : Fin 1 → ℝ, coordPartialC 0 H x = Complex.I * W x ∧
      (1 / 2 : ℂ) * coordPartialC 0 (coordPartialC 0 H) x - (β / 4) * (coordPartialC 0 H x) ^ 2 =
        -(Complex.I / 2) * (W x ^ 2 - 1)) ∧
    ((1 / 2 : ℂ) * coordPartialC 0 (coordPartialC 0 H) 0 - (β / 4) * (coordPartialC 0 H 0) ^ 2 ≠
      -(1 / 2 : ℂ) * (W 0 ^ 2 - 1)) ∧
    ((1 / β) * coordPartialC 0 (coordPartialC 0 ψ) 0 + ((1 / 2 : ℂ) *
      coordPartialC 0 (coordPartialC 0 H) 0 - (β / 4) * (coordPartialC 0 H 0) ^ 2) * ψ 0 ≠
      (E / 2) * ψ 0) ∧
    schrodingerOp 1 1 (fun u ↦ -(1 / 2 : ℂ) * ((u : ℂ) ^ 2 - 1)) (E / 2) ψ₁ 0 ≠ 0 := by
  intro β W H ψ₁ ψ E
  have hsq (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (u : ℂ)) u := by
    convert (hasDerivAt_ofReal u).pow 2 using 1; ring
  have hψ₁_hd (u : ℝ) : HasDerivAt ψ₁ (-(u : ℂ) * ψ₁ u) u := by
    convert ((hsq u).div_const 2).fun_neg.cexp using 1; ring
  have hψ₁_d2 (u : ℝ) : deriv (deriv ψ₁) u = ((u : ℂ) ^ 2 - 1) * ψ₁ u := by
    rw [show deriv ψ₁ = fun t : ℝ ↦ -(t : ℂ) * ψ₁ t from funext fun t ↦ (hψ₁_hd t).deriv]
    exact (((hasDerivAt_ofReal u).fun_neg).fun_mul (hψ₁_hd u)).deriv.trans (by ring)
  have hdH (x : Fin 1 → ℝ) : coordPartialC 0 H x = Complex.I * W x := by
    rw [coordPartialC_apply]; simp only [H, Function.update_self]
    rw [(((hsq (x 0)).div_const 2).const_mul Complex.I).deriv]; simp only [W]; ring
  have hd2H (x : Fin 1 → ℝ) : coordPartialC 0 (coordPartialC 0 H) x = Complex.I := by
    rw [show coordPartialC 0 H = fun y ↦ Complex.I * (y 0 : ℂ) from funext hdH,
      coordPartialC_apply]
    simp_rw [Function.update_self]
    rw [((hasDerivAt_ofReal (x 0)).const_mul Complex.I).deriv]; ring
  have hd2ψ : coordPartialC 0 (coordPartialC 0 ψ) 0 = -1 := by
    rw [show coordPartialC 0 ψ = fun y ↦ deriv ψ₁ (y 0) from funext fun y ↦ by
      rw [coordPartialC_apply]; simp only [ψ, Function.update_self], coordPartialC_apply]
    simp [Function.update_self, hψ₁_d2 0, ψ₁]
  refine ⟨fun u ↦ by rw [schrodingerOp_apply, hψ₁_d2 u]; ring,
    fun x ↦ ⟨hdH x, by rw [hd2H x, hdH x]; simp only [β, W]; rw [mul_pow, Complex.I_sq]; ring⟩,
    fun h ↦ by rw [hd2H 0, hdH 0] at h; have := congrArg Complex.im h; norm_num [β, W] at this,
    by rw [hd2ψ, hd2H 0, hdH 0]; simp only [β, W, ψ, ψ₁, E, Pi.zero_apply, Complex.ofReal_zero]
       norm_num [Complex.ext_iff],
    by rw [schrodingerOp_apply, hψ₁_d2 0]; simp only [ψ₁, E, Complex.ofReal_zero]; norm_num⟩

/-- Imaginary-time Wick rotation: if $\partial_z Q = \mathcal{L}_{\mathrm{FP}} Q$ at $z = i\tau$
with $\beta \ne 0$ and $H \in C^2$, then $\psi(x,\tau) = \exp(\frac{\beta}{2} H(x))\,Q(x, i\tau)$
satisfies $i\partial_\tau\psi = -\frac{1}{\beta}\Delta\psi - V_{\mathrm{eff}}\psi$. -/
theorem wickRotation_fokkerPlanck_to_schrodinger {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : (Fin N → ℝ) → ℝ} (hH : ContDiff ℝ 2 H)
    {Q : (Fin N → ℝ) → ℂ → ℂ} {τ : ℝ}
    (hQ_reg : ContDiff ℝ 2 (fun y ↦ Q y (Complex.I * (τ : ℂ))))
    (hQ_pde : ∀ x : Fin N → ℝ, HasDerivAt (fun z : ℂ ↦ Q x z)
      (paperFokkerPlanckOpC (β : ℂ) (fun y j ↦ (coordPartial j H y : ℂ))
        (fun y ↦ Q y (Complex.I * (τ : ℂ))) x) (Complex.I * (τ : ℂ)))
    (x : Fin N → ℝ) :
    let ψ : (Fin N → ℝ) → ℝ → ℂ := fun y s ↦
      Complex.exp (((β / 2 : ℝ) * H y : ℝ) : ℂ) * Q y (Complex.I * (s : ℂ))
    Complex.I * deriv (fun s : ℝ ↦ ψ x s) τ =
      -(∑ j : Fin N, (1 / (β : ℂ)) * coordPartialC j (coordPartialC j (fun y ↦ ψ y τ)) x +
        (schrodingerPotentialFromDrift β H x : ℂ) * ψ x τ) := by
  intro ψ
  have hψ_reg : ContDiff ℝ 2 (fun y ↦ ψ y τ) := (Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hH))).mul hQ_reg
  have hconj := paperFokkerPlanckOpC_conjugation hβ hH hψ_reg x
  dsimp only at hconj
  rw [← show (fun y ↦ Q y (Complex.I * (τ : ℂ))) =
      fun y ↦ Complex.exp (-(((β / 2 : ℝ) * H y : ℝ) : ℂ)) * ψ y τ from funext fun y ↦ by
    simp only [ψ, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]] at hconj
  have hdt : HasDerivAt (fun s : ℝ ↦ Q x (Complex.I * (s : ℂ)))
      (Complex.I * paperFokkerPlanckOpC (β : ℂ) (fun y j ↦ (coordPartial j H y : ℂ))
        (fun y ↦ Q y (Complex.I * (τ : ℂ))) x) τ := by
    have h1 := (hQ_pde x).scomp τ ((hasDerivAt_ofReal τ).const_mul Complex.I)
    rwa [mul_one, smul_eq_mul] at h1
  rw [(hdt.const_mul (Complex.exp (((β / 2 : ℝ) * H x : ℝ) : ℂ))).deriv, hconj,
    show ∀ a b c : ℂ, Complex.I * (a * (Complex.I * (b * c))) =
      (Complex.I * Complex.I) * (a * b) * c from fun _ _ _ ↦ by ring,
    Complex.I_mul_I, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring

/-- 1D $\beta = 2$ specialization yielding `timeDepSchrodingerResidual 1 1 V ψ₁ x τ = 0` with
$V(x) = \frac{1}{2}(W(x)^2 - W'(x))$ where $W = H_1'$. -/
theorem wickRotation_fokkerPlanck_to_timeDepSchrodinger_oneD
    {H₁ : ℝ → ℝ} (hH₁ : ContDiff ℝ 2 H₁)
    {Q : (Fin 1 → ℝ) → ℂ → ℂ} {τ : ℝ}
    (hQ_reg : ContDiff ℝ 2 (fun y ↦ Q y (Complex.I * (τ : ℂ))))
    (hQ_pde : ∀ y : Fin 1 → ℝ, HasDerivAt (fun z : ℂ ↦ Q y z)
      (paperFokkerPlanckOpC 2 (fun z _ ↦ ((deriv H₁ (z 0) : ℝ) : ℂ))
        (fun z ↦ Q z (Complex.I * (τ : ℂ))) y) (Complex.I * (τ : ℂ)))
    (x : ℝ) :
    let W : ℝ → ℝ := deriv H₁
    let ψ₁ : ℝ → ℝ → ℂ := fun y s ↦ Complex.exp (H₁ y : ℂ) * Q (fun _ ↦ y) (Complex.I * (s : ℂ))
    timeDepSchrodingerResidual 1 1
      (fun y _ ↦ (1 / 2 : ℂ) * ((W y : ℂ) ^ 2 - ((deriv W y : ℝ) : ℂ))) ψ₁ x τ = 0 := by
  intro W ψ₁
  let H : (Fin 1 → ℝ) → ℝ := fun y ↦ H₁ (y 0)
  have hH : ContDiff ℝ 2 H := hH₁.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)
  have hdH (z : Fin 1 → ℝ) : coordPartial 0 H z = W (z 0) := by
    rw [coordPartial_eq_deriv_update]; simp only [H, Function.update_self]; rfl
  have hd2H (z : Fin 1 → ℝ) : coordPartial 0 (coordPartial 0 H) z = deriv W (z 0) := by
    rw [show coordPartial 0 H = fun y ↦ W (y 0) from funext hdH, coordPartial_eq_deriv_update]
    simp only [Function.update_self]
  have hwick := wickRotation_fokkerPlanck_to_schrodinger (β := 2) two_ne_zero hH hQ_reg
    (fun y ↦ by rw [show (fun z (j : Fin 1) ↦ (coordPartial j H z : ℂ)) = fun z _ ↦
      ((deriv H₁ (z 0) : ℝ) : ℂ) from funext fun z ↦ funext fun j ↦ by
        rw [Fin.eq_zero j, hdH z]]; exact hQ_pde y) (fun _ ↦ x)
  rw [show (fun (y : Fin 1 → ℝ) (s : ℝ) ↦ Complex.exp (((2 / 2 : ℝ) * H y : ℝ) : ℂ) *
      Q y (Complex.I * (s : ℂ))) = fun y s ↦ ψ₁ (y 0) s from funext fun y ↦ funext fun s ↦ by
    simp only [ψ₁, H]; rw [← funext fun i ↦ congrArg y (Fin.eq_zero i)]; norm_num] at hwick
  have hd2ψ : coordPartialC 0 (coordPartialC 0 (fun y : Fin 1 → ℝ ↦ ψ₁ (y 0) τ))
      (fun _ ↦ x) = deriv (deriv (fun y ↦ ψ₁ y τ)) x := by
    rw [show coordPartialC 0 (fun y : Fin 1 → ℝ ↦ ψ₁ (y 0) τ) = fun y ↦ deriv (fun u ↦ ψ₁ u τ)
      (y 0) from funext fun y ↦ by rw [coordPartialC_apply]; simp only [Function.update_self],
      coordPartialC_apply]
    simp only [Function.update_self]
  simp only [Fin.sum_univ_one, hd2ψ, schrodingerPotentialFromDrift_apply, hd2H, hdH] at hwick
  rw [timeDepSchrodingerResidual_apply, mul_one, hwick]; push_cast; ring

/-- Non-vacuity witness for `wickRotation_fokkerPlanck_to_schrodinger` on the first excited
1D harmonic oscillator mode $Q(y, z) = y_0 \exp(-y_0^2 - z)$ ($\beta = 2$, $H(y) = y_0^2 / 2$). -/
theorem wickRotation_harmonic_oscillator_witness (x : Fin 1 → ℝ) (τ : ℝ) :
    let H : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0 ^ 2 / 2
    let Q : (Fin 1 → ℝ) → ℂ → ℂ := fun y z ↦
      (y 0 : ℂ) * Complex.exp (-((y 0 : ℂ) ^ 2) - z)
    let ψ : (Fin 1 → ℝ) → ℝ → ℂ := fun y s ↦
      Complex.exp (((2 / 2 : ℝ) * H y : ℝ) : ℂ) * Q y (Complex.I * (s : ℂ))
    ContDiff ℝ 2 H ∧ ContDiff ℝ 2 (fun y ↦ Q y (Complex.I * (τ : ℂ))) ∧
      (∀ y : Fin 1 → ℝ, HasDerivAt (fun z : ℂ ↦ Q y z)
        (paperFokkerPlanckOpC 2 (fun z j ↦ (coordPartial j H z : ℂ))
          (fun z ↦ Q z (Complex.I * (τ : ℂ))) y) (Complex.I * (τ : ℂ))) ∧
      Complex.I * deriv (fun s : ℝ ↦ ψ x s) τ =
        -(∑ j : Fin 1, (1 / (2 : ℂ)) * coordPartialC j (coordPartialC j (fun y ↦ ψ y τ)) x +
          (schrodingerPotentialFromDrift 2 H x : ℂ) * ψ x τ) := by
  intro H Q ψ
  have hH : ContDiff ℝ 2 H := ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).pow 2).div_const 2
  have hφ : ContDiff ℝ 2 (fun y : Fin 1 → ℝ ↦ (y 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)
  have hQ_reg : ContDiff ℝ 2 (fun y ↦ Q y (Complex.I * (τ : ℂ))) :=
    hφ.mul (Complex.contDiff_exp.comp ((hφ.pow 2).neg.sub contDiff_const))
  have hdH (z : Fin 1 → ℝ) : coordPartial 0 H z = z 0 := by
    rw [coordPartial_eq_deriv_update]; simp [H]
  have hQ_pde (y : Fin 1 → ℝ) : HasDerivAt (fun z : ℂ ↦ Q y z)
      (paperFokkerPlanckOpC 2 (fun z j ↦ (coordPartial j H z : ℂ))
        (fun z ↦ Q z (Complex.I * (τ : ℂ))) y) (Complex.I * (τ : ℂ)) := by
    have hdt : HasDerivAt (fun z ↦ Q y z) (-Q y (Complex.I * (τ : ℂ))) (Complex.I * (τ : ℂ)) := by
      have h1 := (((hasDerivAt_const (Complex.I * (τ : ℂ)) (-((y 0 : ℂ) ^ 2))).fun_sub
        (hasDerivAt_id _)).cexp).const_mul (y 0 : ℂ)
      rw [show (fun x ↦ (y 0 : ℂ) * Complex.exp (-((y 0 : ℂ) ^ 2) - id x)) = Q y from rfl,
        show (y 0 : ℂ) * (Complex.exp (-((y 0 : ℂ) ^ 2) - id (Complex.I * (τ : ℂ))) * (0 - 1)) =
          -Q y (Complex.I * (τ : ℂ)) by simp only [Q, id_eq]; ring] at h1
      exact h1
    let c : ℂ := Complex.exp (-(Complex.I * (τ : ℂ)))
    have hc (z : Fin 1 → ℝ) : Q z (Complex.I * (τ : ℂ)) =
        (z 0 : ℂ) * Complex.exp (-((z 0 : ℂ) ^ 2)) * c := by
      simp only [Q, c, sub_eq_add_neg, Complex.exp_add]; ring
    have hsq (z₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (z₀ : ℂ)) z₀ := by
      convert (hasDerivAt_ofReal z₀).pow 2 using 1; ring
    have hmode (F : (Fin 1 → ℝ) → ℂ) (p p' : ℝ → ℂ)
        (hF : ∀ z, F z = p (z 0) * Complex.exp (-((z 0 : ℂ) ^ 2)) * c)
        (hp : ∀ z₀, HasDerivAt p (p' z₀) z₀) (z : Fin 1 → ℝ) : coordPartialC 0 F z =
          (p' (z 0) - 2 * (z 0 : ℂ) * p (z 0)) * Complex.exp (-((z 0 : ℂ) ^ 2)) * c := by
      rw [coordPartialC_apply, show (fun t : ℝ ↦ F (Function.update z 0 t)) = fun t : ℝ ↦ p t *
        Complex.exp (-((t : ℂ) ^ 2)) * c from funext fun t ↦ by rw [hF]; simp,
        (((hp (z 0)).fun_mul (((hsq (z 0)).fun_neg).cexp)).mul_const c).deriv]; ring
    have hd1 := hmode (fun z ↦ Q z (Complex.I * (τ : ℂ))) _ _ hc hasDerivAt_ofReal
    have hd2 := hmode (coordPartialC 0 (fun z ↦ Q z (Complex.I * (τ : ℂ))))
      (fun t ↦ 1 - 2 * (t : ℂ) ^ 2) (fun t ↦ -4 * (t : ℂ)) (fun z ↦ by rw [hd1 z]; ring)
      (fun z₀ ↦ by
        convert (hasDerivAt_const z₀ (1 : ℂ)).fun_sub ((hsq z₀).const_mul 2) using 1; ring) y
    have hdb := hmode (fun z ↦ (coordPartial 0 H z : ℂ) * Q z (Complex.I * (τ : ℂ)))
      (fun t ↦ (t : ℂ) ^ 2) (fun t ↦ 2 * (t : ℂ)) (fun z ↦ by rw [hdH, hc]; ring) hsq y
    rwa [show paperFokkerPlanckOpC 2 (fun z j ↦ (coordPartial j H z : ℂ))
      (fun z ↦ Q z (Complex.I * (τ : ℂ))) y = -Q y (Complex.I * (τ : ℂ)) by
        rw [paperFokkerPlanckOpC_apply, Fin.sum_univ_one, hd2, hdb, hc y]; ring]
  exact ⟨hH, hQ_reg, hQ_pde, wickRotation_fokkerPlanck_to_schrodinger two_ne_zero hH hQ_reg
    hQ_pde x⟩

end Papers.arxiv_2107_06494
