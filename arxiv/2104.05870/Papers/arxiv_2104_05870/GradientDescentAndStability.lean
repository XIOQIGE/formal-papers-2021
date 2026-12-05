/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import «Papers».arxiv_2104_05870.ConvexificationTheorem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Gradient Descent Convergence, Noise Stability, and Dirichlet Nonuniqueness

Formalizes Remark 4.1 (`\label{4.2222}`), Lipschitz continuity of the Riesz gradient
(`\eqref{4.13}`), Theorem 4.2 (`\label{thm 4.2}`, `\eqref{gdm}`, `\eqref{4.1313}`), Theorem 4.3
(`\label{thm 4.3}`, `\eqref{4.1717}`), and the combined noisy gradient-descent error estimate from
Section 4 (lines 729--1116) of Klibanov, Nguyen, and Tran (`arXiv:2104.05870`).

## Main declarations

* `Papers.«arxiv-2104.05870».eigenvalue_dirichlet_nonunique`: Remark 4.1 (`\label{4.2222}`),
  Dirichlet nonuniqueness for $-\epsilon_0 \Delta u - u = 0$ at the first Dirichlet eigenvalue.
* `Papers.«arxiv-2104.05870».costFunctionalDeriv_lipschitzOn`,
  `Papers.«arxiv-2104.05870».rieszGradient_lipschitzOn_uniform_eta`,
  `Papers.«arxiv-2104.05870».rieszGradient_lipschitzOn`: Lipschitz continuity (`\eqref{4.13}`).
* `Papers.«arxiv-2104.05870».gradientDescentSeq`,
  `Papers.«arxiv-2104.05870».gradientDescentSeq_zero`,
  `Papers.«arxiv-2104.05870».gradientDescentSeq_succ`,
  `Papers.«arxiv-2104.05870».gradientDescentSeq_mem_admissibleSet`: gradient descent iterates
  (`\eqref{gdm}`).
* `Papers.«arxiv-2104.05870».gradientDescent_converges`: Theorem 4.2 (`\label{thm 4.2}`),
  geometric $H^p(\Omega)$ convergence (`\eqref{4.1313}`) with step-size threshold depending on
  $\eta$ and $F$.
* `Papers.«arxiv-2104.05870».theorem4_2_step_size_depends_on_eta_counterexample`: counterexample
  showing that the step-size bound $\kappa_0$ in Theorem 4.2 cannot omit $\eta$.
* `Papers.«arxiv-2104.05870».noisy_minimizer_stability`,
  `Papers.«arxiv-2104.05870».noisy_minimizer_stability_uniform`: Theorem 4.3 (`\label{thm 4.3}`),
  $H^1(\Omega)$ stability (`\eqref{4.1717}`) on $H^\delta \cap \overline{B(M)}$, for arbitrary
  $\eta > 0$ and uniformly for $\eta \in (0, 1]$.
* `Papers.«arxiv-2104.05870».gradientDescent_noisy_combined_bound`: combined noisy gradient
  descent $H^1(\Omega)$ error bound (`\label{sec conv}`, lines 1104--1109).

## Source correspondence

Section 4 (lines 729--1116) of `paper-revision-no_color.tex`
(`arXiv:2104.05870`): Remark 4.1 (`\label{4.2222}`), Lipschitz estimate `\eqref{4.13}`,
Theorem 4.2 (`\label{thm 4.2}`, `\eqref{gdm}`, `\eqref{4.1313}`), Theorem 4.3 (`\label{thm 4.3}`,
`\eqref{4.1717}`), and lines 1104--1109.

## Formalization notes

In Theorem 4.2 (`\label{thm 4.2}`, line 960), the statement claims that $\kappa_0 \in (0, 1)$
depends only on $(\lambda, \beta, R, r, b, d, M, \epsilon_0)$, omitting $\eta$ (and $F$), whereas
line 1013 sets $\kappa_0 = \eta L^{-2}$; `theorem4_2_step_size_depends_on_eta_counterexample`
exhibits an explicit counterexample showing that $\kappa_0$ must depend on $\eta$, and
`gradientDescent_converges` formalizes the repaired bound.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2104_05870

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 4.0: Dirichlet Nonuniqueness at an Eigenvalue (Remark 4.1) -/

section DirichletNonuniqueness

/-- **Remark 4.1 (`\label{4.2222}`)**: For $F(\mathbf{x}, s, \mathbf{p}) = -s$ and boundary
datum $f = 0$, taking $\epsilon_0 = \frac{1}{d}(2R/\pi)^2$ places $1/\epsilon_0$ at the first
Dirichlet eigenvalue of $-\Delta$ on $\Omega = (-R, R)^d$, so the pure Dirichlet problem
$-\epsilon_0 \Delta u - u = 0$ with $u|_{\partial\Omega} = 0$ admits distinct smooth solutions
($\prod_i \cos(\pi x_i / (2R))$ and $0$). -/
theorem eigenvalue_dirichlet_nonunique (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ s _ ↦ -s
    let eps0 : ℝ := (1 / (d : ℝ)) * (2 * R / Real.pi) ^ 2
    0 < eps0 ∧
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ⊤ u₁ ∧ ContDiff ℝ ⊤ u₂ ∧ u₁ ≠ u₂ ∧
      (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u₁ x = 0) ∧
      (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        -eps0 * Δ u₁ x + F x (u₁ x) (gradient u₁ x) = 0) ∧
      (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u₂ x = 0) ∧
      (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        -eps0 * Δ u₂ x + F x (u₂ x) (gradient u₂ x) = 0) := by
  let F : Vec d → ℝ → Vec d → ℝ := fun _ s _ ↦ -s
  let eps0 : ℝ := (1 / (d : ℝ)) * (2 * R / Real.pi) ^ 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hpi : 0 < Real.pi := Real.pi_pos
  have heps0 : 0 < eps0 := by dsimp only [eps0]; positivity
  let a : ℝ := Real.pi / (2 * R)
  let u : Vec d → ℝ := fun x ↦ ∏ i : Fin d, Real.cos (a * x i)
  have hu_cd : ContDiff ℝ ⊤ u := by
    have hprod : ContDiff ℝ ⊤ (∏ i : Fin d, fun x : Vec d ↦ Real.cos (a * x i)) :=
      Finset.prod_induction (fun i ↦ fun x : Vec d ↦ Real.cos (a * x i))
        (fun g ↦ ContDiff ℝ ⊤ g) (fun _ _ hg hh ↦ hg.mul hh) contDiff_const
        fun i _ ↦ (contDiff_const.mul (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).contDiff).cos
    have heq : u = ∏ i : Fin d, fun x : Vec d ↦ Real.cos (a * x i) := by
      ext x; simp [u]
    exact heq ▸ hprod
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hval : u 0 = 1 := by simp [u]
    have hz : u 0 = 0 := congrFun h0 0
    linarith only [hval, hz]
  have hu_fr : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), u x = 0 := by
    intro x hx; rw [frontier_cubeOpen_eq d hR] at hx
    have hnot : ¬ ∀ i : Fin d, x i ∈ Ioo (-R) R := hx.2
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    have hxi : x i = -R ∨ x i = R := by
      have hcl := hx.1 i; rw [mem_Icc] at hcl; rw [mem_Ioo] at hi; push Not at hi
      by_cases hlt : -R < x i
      · exact Or.inr (le_antisymm hcl.2 (hi hlt))
      · exact Or.inl (le_antisymm (not_lt.1 hlt) hcl.1)
    have hcos : Real.cos (a * x i) = 0 := by
      rcases hxi with hr | hr
      · rw [hr, show a * (-R) = -(Real.pi / 2) from by dsimp only [a]; field_simp [hR.ne'],
          Real.cos_neg, Real.cos_pi_div_two]
      · rw [hr, show a * R = Real.pi / 2 from by dsimp only [a]; field_simp [hR.ne'],
          Real.cos_pi_div_two]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hcos
  have hu_pde : ∀ x ∈ (cubeOpen d R : Set (Vec d)),
      -eps0 * Δ u x + F x (u x) (gradient u x) = 0 := by
    intro x _
    let e : Fin d → Vec d := fun i ↦ EuclideanSpace.basisFun (Fin d) ℝ i
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu_cd.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
    have hlap : Δ u x = ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u y (e i)) x (e i) :=
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfd_diff
    have hdiag : ∀ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u y (e i)) x (e i) = -a ^ 2 * u x := by
      intro i
      let c : ℝ := ∏ j ∈ Finset.univ.erase i, Real.cos (a * x j)
      have he_apply : ∀ (s : ℝ) (j : Fin d),
          (x + s • e i) j = if j = i then x i + s else x j := fun s j ↦ by
        simp only [e, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hslice : ∀ s : ℝ, u (x + s • e i) = Real.cos (a * (x i + s)) * c := fun s ↦ by
        dsimp only [u, c]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.cos (a * (x + s • e i) j))
          (Finset.mem_univ i), he_apply s i, ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [he_apply s j, ite_eq_right (Finset.mem_erase.1 hj).1]
      have hd1 : ∀ s : ℝ,
          fderiv ℝ u (x + s • e i) (e i) = -(a * c) * Real.sin (a * (x i + s)) := fun s ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • e i) (e i) s := by
          simpa using ((hasDerivAt_id s).smul_const (e i)).const_add x
        have hd_lhs : HasDerivAt (fun t : ℝ ↦ u (x + t • e i))
            (fderiv ℝ u (x + s • e i) (e i)) s := by
          have hfd : HasFDerivAt u (fderiv ℝ u (x + s • e i)) (x + s • e i) :=
            (hu_cd.differentiable (by simp) (x + s • e i)).hasFDerivAt
          exact hfd.comp_hasDerivAt s hlin
        have harg : HasDerivAt (fun t : ℝ ↦ a * (x i + t)) a s := by
          simpa using ((hasDerivAt_id s).const_add (x i)).const_mul a
        have hd_rhs : HasDerivAt (fun t : ℝ ↦ Real.cos (a * (x i + t)) * c)
            (-(a * c) * Real.sin (a * (x i + s))) s := by
          have hc := ((Real.hasDerivAt_cos _).comp s harg).mul_const c
          convert hc using 1
          · ext t; dsimp [Function.comp_def]
          · ring
        exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq (Eventually.of_forall hslice))
      have hlin0 : HasDerivAt (fun t : ℝ ↦ x + t • e i) (e i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
      have hd2_lhs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + t • e i) (e i))
          (fderiv ℝ (fun y ↦ fderiv ℝ u y (e i)) x (e i)) 0 := by
        have hfd0 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z (e i)) x :=
          (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp x hfd_diff
        have hfd0' : HasFDerivAt (fun z ↦ fderiv ℝ u z (e i))
            (fderiv ℝ (fun z ↦ fderiv ℝ u z (e i)) x) (x + (0 : ℝ) • e i) := by
          simpa using hfd0.hasFDerivAt
        exact hfd0'.comp_hasDerivAt (0 : ℝ) hlin0
      have harg0 : HasDerivAt (fun t : ℝ ↦ a * (x i + t)) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul a
      have hd2_rhs : HasDerivAt (fun t : ℝ ↦ -(a * c) * Real.sin (a * (x i + t)))
          (-a ^ 2 * u x) 0 := by
        have hs := ((Real.hasDerivAt_sin _).comp (0 : ℝ) harg0).const_mul (-(a * c))
        have hux : u x = Real.cos (a * x i) * c := by simpa using hslice 0
        convert hs using 1
        · ext t; dsimp [Function.comp_def]
        · rw [add_zero, hux]; ring
      exact hd2_lhs.unique (hd2_rhs.congr_of_eventuallyEq (Eventually.of_forall hd1))
    rw [hlap]; simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [F, eps0, a]; field_simp [hd_pos.ne', hR.ne', hpi.ne']; ring
  have h0_lap : ∀ x, Δ (0 : Vec d → ℝ) x = 0 := fun x ↦ by
    change Δ (fun _ : Vec d ↦ (0 : ℝ)) x = 0; simp [laplacian_const]
  refine ⟨heps0, u, 0, hu_cd, contDiff_const, hu_ne, hu_fr, hu_pde, fun _ _ ↦ rfl, fun x _ ↦ ?_⟩
  simp [h0_lap x]

end DirichletNonuniqueness

/-! ### Section 4.6: Lipschitz Continuity of $DJ_{\lambda,\beta,\eta}$ and $J'$ -/

section LipschitzGradient

/-- Lipschitz continuity of `costFunctionalDeriv` on `Metric.closedBall 0 M`, with a base
Lipschitz constant `L_base` independent of `eta`. -/
theorem costFunctionalDeriv_lipschitzOn (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ L_base > 0, ∀ eta : ℝ,
      ∀ u₁ ∈ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ u₂ ∈ Metric.closedBall (0 : HpSpace d R p) M,
        ‖costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₁ -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₂‖ ≤
          (L_base + 2 * |eta|) * ‖u₁ - u₂‖ := by
  obtain ⟨C_emb, hC_emb, hsob⟩ := exists_sobolev_c2_and_laplacian_bound d R hR p hp
  obtain ⟨B_A, _, C_L, _, hres⟩ := exists_costResidual_bound p hp hR eps0 hF M hM
  obtain ⟨_, _, _, _, L_F, hL_F, _, hF_lip⟩ := exists_F_bounds_on_cube_box d hR hF (C_emb * M)
  let C_A : ℝ := |eps0| * (d : ℝ) * C_emb + 2 * L_F * C_emb
  let C_int : ℝ := Real.exp (2 * |lam|) * (C_A * C_L + 4 * B_A * L_F * C_emb ^ 2)
  let L_base : ℝ := 2 * C_int * volume.real (cubeOpen d R : Set (Vec d)) + 1
  refine ⟨L_base, by positivity, fun eta u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hu₁ hu₂
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  let w := carlemanWeight d lam beta r b
  let A₁ := costResidual d R hR p hp eps0 F u₁
  let A₂ := costResidual d R hR p hp eps0 F u₂
  let L₁ := costLinResidual d R hR p hp eps0 F u₁ h
  let L₂ := costLinResidual d R hR p hp eps0 F u₂ h
  have hi₁ := integrableOn_costDeriv_integrand p hp hR lam beta r b eps0 hbeta hr hb hF u₁ h
  have hi₂ := integrableOn_costDeriv_integrand p hp hR lam beta r b eps0 hbeta hr hb hF u₂ h
  have hdiff : (costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₁ -
      costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₂) h =
      2 * (∫ x in cubeOpen d R, w x * (A₁ x * L₁ x - A₂ x * L₂ x)) +
        2 * eta * ⟪u₁ - u₂, h⟫_ℝ := by
    rw [sub_apply, costFunctionalDeriv_eq_costResidual, costFunctionalDeriv_eq_costResidual,
      inner_sub_left]
    have hint_sub : (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
          costResidual d R hR p hp eps0 F u₁ x * costLinResidual d R hR p hp eps0 F u₁ h x) -
        (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
          costResidual d R hR p hp eps0 F u₂ x * costLinResidual d R hR p hp eps0 F u₂ h x) =
        ∫ x in cubeOpen d R, w x * (A₁ x * L₁ x - A₂ x * L₂ x) := by
      rw [← MeasureTheory.integral_sub hi₁ hi₂]
      refine setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x _ ↦ ?_
      dsimp only [Pi.sub_apply, w, A₁, A₂, L₁, L₂]; ring
    linarith only [hint_sub]
  have hpt : ∀ x ∈ (cubeOpen d R : Set (Vec d)),
      |w x * (A₁ x * L₁ x - A₂ x * L₂ x)| ≤ C_int * ‖u₁ - u₂‖ * ‖h‖ := fun x hx ↦ by
    obtain ⟨hFl, hds_lip, hgp_lip, _⟩ :=
      sobolev_F_lip_bounds p hp F hC_emb hL_F hsob hF_lip hu₂ hu₁ hx
    have hw_bd := (carlemanWeight_bounds d lam beta r b hR (zero_lt_one.trans hbeta) hr hb
      (cubeOpen_subset_cubeClosed d R hx)).2
    have hdiff_s : |sobolevC2Rep d R hR p hp (u₁ - u₂) x| ≤ C_emb * ‖u₁ - u₂‖ :=
      (hsob (u₁ - u₂) x hx).1
    have hdiff_g : ‖gradient (sobolevC2Rep d R hR p hp (u₁ - u₂)) x‖ ≤ C_emb * ‖u₁ - u₂‖ :=
      (hsob (u₁ - u₂) x hx).2.1
    have hdiff_lap : |Δ (sobolevC2Rep d R hR p hp (u₁ - u₂)) x| ≤ (d : ℝ) * C_emb * ‖u₁ - u₂‖ :=
      (hsob (u₁ - u₂) x hx).2.2
    have hA_diff : |A₁ x - A₂ x| ≤ C_A * ‖u₁ - u₂‖ := by
      have hl : Δ (sobolevC2Rep d R hR p hp u₁) x - Δ (sobolevC2Rep d R hR p hp u₂) x =
          Δ (sobolevC2Rep d R hR p hp (u₁ - u₂)) x :=
        (laplacian_sobolevC2Rep_sub u₁ u₂ hx).symm
      have heq : A₁ x - A₂ x = -eps0 * Δ (sobolevC2Rep d R hR p hp (u₁ - u₂)) x +
          (F x (sobolevC2Rep d R hR p hp u₁ x) (gradient (sobolevC2Rep d R hR p hp u₁) x) -
           F x (sobolevC2Rep d R hR p hp u₂ x) (gradient (sobolevC2Rep d R hR p hp u₂) x)) := by
        dsimp only [A₁, A₂]; rw [costResidual_apply, costResidual_apply, ← hl]; ring
      rw [heq]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg]
      exact (add_le_add (mul_le_mul_of_nonneg_left hdiff_lap (abs_nonneg _)) (hFl.trans
        (mul_le_mul_of_nonneg_left (add_le_add hdiff_s hdiff_g) hL_F.le))).trans_eq
        (by dsimp only [C_A]; ring)
    have hL_diff : |L₁ x - L₂ x| ≤ 4 * L_F * C_emb ^ 2 * ‖u₁ - u₂‖ * ‖h‖ := by
      have hh := hsob h x hx
      have heq : L₁ x - L₂ x =
          (deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u₁) x))
              (sobolevC2Rep d R hR p hp u₁ x) -
            deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u₂) x))
              (sobolevC2Rep d R hR p hp u₂ x)) * (sobolevC2Rep d R hR p hp h x) +
          ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u₁ x) q)
              (gradient (sobolevC2Rep d R hR p hp u₁) x) -
            gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u₂ x) q)
              (gradient (sobolevC2Rep d R hR p hp u₂) x),
            gradient (sobolevC2Rep d R hR p hp h) x⟫_ℝ := by
        dsimp only [L₁, L₂]; rw [costLinResidual_apply, costLinResidual_apply, inner_sub_left]; ring
      rw [heq]; refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      have h1 : |deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u₁) x))
            (sobolevC2Rep d R hR p hp u₁ x) -
          deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u₂) x))
            (sobolevC2Rep d R hR p hp u₂ x)| * |sobolevC2Rep d R hR p hp h x| ≤
          (2 * L_F * C_emb * ‖u₁ - u₂‖) * (C_emb * ‖h‖) :=
        mul_le_mul hds_lip hh.1 (abs_nonneg _) (by positivity)
      have h2 : |⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u₁ x) q)
              (gradient (sobolevC2Rep d R hR p hp u₁) x) -
            gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u₂ x) q)
              (gradient (sobolevC2Rep d R hR p hp u₂) x),
            gradient (sobolevC2Rep d R hR p hp h) x⟫_ℝ| ≤
          (2 * L_F * C_emb * ‖u₁ - u₂‖) * (C_emb * ‖h‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgp_lip hh.2.1 (norm_nonneg _) (by positivity))
      exact (add_le_add h1 h2).trans_eq (by ring)
    have hAL : |A₁ x * L₁ x - A₂ x * L₂ x| ≤
        (C_A * C_L + 4 * B_A * L_F * C_emb ^ 2) * ‖u₁ - u₂‖ * ‖h‖ := by
      rw [show A₁ x * L₁ x - A₂ x * L₂ x = (A₁ x - A₂ x) * L₁ x + A₂ x * (L₁ x - L₂ x) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have ht1 : |A₁ x - A₂ x| * |L₁ x| ≤ (C_A * ‖u₁ - u₂‖) * (C_L * ‖h‖) :=
        mul_le_mul hA_diff ((hres u₁ hu₁).2 h x hx) (abs_nonneg _) (by positivity)
      have ht2 : |A₂ x| * |L₁ x - L₂ x| ≤ B_A * (4 * L_F * C_emb ^ 2 * ‖u₁ - u₂‖ * ‖h‖) :=
        mul_le_mul ((hres u₂ hu₂).1 x hx) hL_diff (abs_nonneg _) (by positivity)
      exact (add_le_add ht1 ht2).trans_eq (by ring)
    rw [abs_mul, abs_of_nonneg (carlemanWeight_pos d lam beta r b x).le]
    exact (mul_le_mul hw_bd hAL (abs_nonneg _) (Real.exp_pos _).le).trans_eq
      (by dsimp only [C_int]; ring)
  have hint : |∫ x in cubeOpen d R, w x * (A₁ x * L₁ x - A₂ x * L₂ x)| ≤
      C_int * ‖u₁ - u₂‖ * ‖h‖ * volume.real (cubeOpen d R : Set (Vec d)) :=
    abs_setIntegral_cubeOpen_le hpt
  rw [Real.norm_eq_abs, hdiff]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_two, abs_mul, abs_mul, abs_two]
  have hin : |eta| * |⟪u₁ - u₂, h⟫_ℝ| ≤ |eta| * (‖u₁ - u₂‖ * ‖h‖) :=
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have h1 : 2 * |∫ x in cubeOpen d R, w x * (A₁ x * L₁ x - A₂ x * L₂ x)| +
      2 * |eta| * |⟪u₁ - u₂, h⟫_ℝ| ≤
      (2 * C_int * volume.real (cubeOpen d R : Set (Vec d)) + 2 * |eta|) * ‖u₁ - u₂‖ * ‖h‖ := by
    nlinarith only [hint, hin]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (show 2 * C_int * volume.real (cubeOpen d R : Set (Vec d)) + 2 * |eta| ≤ L_base + 2 * |eta|
        from by dsimp only [L_base]; linarith only)
      (norm_nonneg _))
    (norm_nonneg _))

/-- Uniform-in-`eta` Lipschitz bound (`\eqref{4.13}`) for the Riesz gradient `rieszGradient`
on `Metric.closedBall 0 M`. -/
theorem rieszGradient_lipschitzOn_uniform_eta (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ L_base > 0, ∀ eta : ℝ,
      ∀ u₁ ∈ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ u₂ ∈ Metric.closedBall (0 : HpSpace d R p) M,
        ‖rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₁ -
            rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₂‖ ≤
          (L_base + 2 * |eta|) * ‖u₁ - u₂‖ := by
  obtain ⟨L_base, hL, hlip⟩ := costFunctionalDeriv_lipschitzOn d R hR p hp lam beta r b eps0
    hbeta hr hb F hF M hM
  exact ⟨L_base, hL, fun eta u₁ hu₁ u₂ hu₂ ↦ (norm_rieszGradient_sub_le d R hR p hp lam beta r b
    eps0 eta F hF hr hb hbeta u₁ u₂).trans (hlip eta u₁ hu₁ u₂ hu₂)⟩

/-- **Lipschitz continuity of the Riesz gradient (`\eqref{4.13}`)**: for fixed parameters
$\lambda, \beta, r, b, \epsilon_0, \eta, F, M$, `rieszGradient` is Lipschitz continuous on
$\overline{B(M)}$. -/
theorem rieszGradient_lipschitzOn (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ L > 0, ∀ u₁ ∈ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ u₂ ∈ Metric.closedBall (0 : HpSpace d R p) M,
        ‖rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₁ -
            rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u₂‖ ≤
          L * ‖u₁ - u₂‖ := by
  obtain ⟨L_base, hL, hlip⟩ := rieszGradient_lipschitzOn_uniform_eta d R hR p hp lam beta r b eps0
    hbeta hr hb F hF M hM
  exact ⟨L_base + 2 * |eta|, by positivity, hlip eta⟩

end LipschitzGradient

/-! ### Section 4.7: Gradient Descent Sequence and Theorem 4.2 -/

section GradientDescent

section SequenceDef

variable (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
  (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
    F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
  (hr : R + 1 < r) (hb : R + r < b) (hbeta : 1 < beta)

/-- The gradient descent iteration sequence (`\eqref{gdm}`) defined recursively by
$u^{(0)} = u_0$ and $u^{(k)} = u^{(k-1)} - \kappa J'_{\lambda,\beta,\eta}(u^{(k-1)})$. -/
def gradientDescentSeq (kappa : ℝ) (u0 : HpSpace d R p) : ℕ → HpSpace d R p
  | 0 => u0
  | k + 1 =>
    let u := gradientDescentSeq kappa u0 k
    u - kappa • (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u : HpSpace d R p)

@[simp]
theorem gradientDescentSeq_zero (kappa : ℝ) (u0 : HpSpace d R p) :
    gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 0 = u0 := by
  rfl

theorem gradientDescentSeq_succ (kappa : ℝ) (u0 : HpSpace d R p) (k : ℕ) :
    gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 (k + 1) =
      gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 k -
        kappa • (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta
          (gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 k) :
            HpSpace d R p) := by rfl

/-- Every iterate of `gradientDescentSeq` starting in $H$ remains in $H$. -/
theorem gradientDescentSeq_mem_admissibleSet {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (kappa : ℝ) {u0 : HpSpace d R p} (hu0 : u0 ∈ admissibleSet d R hR p hp f g) (k : ℕ) :
    gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 k ∈
      admissibleSet d R hR p hp f g := by
  induction k with
  | zero => exact hu0
  | succ k ih =>
    rw [gradientDescentSeq_succ, sub_eq_add_neg, ← neg_smul]
    exact add_mem_admissibleSet ih ((testSubspace d R hR p hp).smul_mem (-kappa)
      (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta _).2)

end SequenceDef

/-- **Theorem 4.2 (`\label{thm 4.2}`, `\eqref{4.1313}`)**: For $\lambda > \lambda_0$, $\eta > 0$,
and step sizes $\kappa \in (0, \kappa_0)$ with $\kappa_0 \in (0, 1)$ depending on
$(\lambda, \beta, R, r, b, d, M, \epsilon_0, \eta, F)$, whenever the minimizer $u_{\min}$ of
$J_{\lambda,\beta,\eta}$ on $H \cap \overline{B(M)}$ and the initial iterate $u^{(0)}$ both lie
in $H \cap B(M/3)$, the gradient descent iterates remain in $H \cap B(M)$ and converge
geometrically in $H^p(\Omega)$:
$\|u^{(k)} - u_{\min}\|_{H^p(\Omega)} \le \theta^{k/2} \|u^{(0)} - u_{\min}\|_{H^p(\Omega)}$. -/
theorem gradientDescent_converges (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 < M) :
    ∃ lam₀ > 1, ∀ lam > lam₀, ∀ eta > 0, ∃ kappa₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ kappa ∈ Set.Ioo (0 : ℝ) kappa₀, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ),
        ∀ u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.ball (0 : HpSpace d R p) (M / 3),
          (∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
            costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
              costFunctional d R hR p hp lam beta r b eps0 eta F v) →
          ∀ u0 ∈ admissibleSet d R hR p hp f g ∩ Metric.ball (0 : HpSpace d R p) (M / 3),
            (∀ k : ℕ,
              gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 k ∈
                admissibleSet d R hR p hp f g ∩ Metric.ball (0 : HpSpace d R p) M) ∧
            (∀ k ≥ 1,
              ‖gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 k -
                  u_min‖ ≤
                θ ^ ((k : ℝ) / 2) * ‖u0 - u_min‖) := by
  obtain ⟨lam₀, hlam₀, C, _, hconv⟩ := convexification_strong_convexity_uniform d R hR p hp
    beta r b eps0 hbeta hr hb heps0 F hF M hM
  refine ⟨lam₀, hlam₀, fun lam hlam eta heta ↦ ?_⟩
  obtain ⟨L, _, hlip⟩ := rieszGradient_lipschitzOn d R hR p hp lam beta r b eps0 eta hbeta hr hb
    F hF M hM.le
  let L' : ℝ := max L (eta + 1)
  have hL'_gt_eta : eta < L' := (lt_add_one eta).trans_le (le_max_right L (eta + 1))
  have hL_le : L ≤ L' := le_max_left L (eta + 1)
  have hL'_pos : 0 < L' := heta.trans hL'_gt_eta
  let kappa₀ : ℝ := min (1 / 2) (eta / (L' ^ 2))
  have hkappa₀ : kappa₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos heta (sq_pos_of_pos hL'_pos)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨kappa₀, hkappa₀, fun kappa hkappa ↦ ?_⟩
  have hk_pos : 0 < kappa := hkappa.1
  have hk_lt_eta_div : kappa < eta / (L' ^ 2) := hkappa.2.trans_le (min_le_right _ _)
  let θ : ℝ := 1 - 2 * kappa * eta + kappa ^ 2 * L' ^ 2
  have hθ_pos : 0 < θ := by
    have h1 : θ = (1 - kappa * eta) ^ 2 + kappa ^ 2 * (L' ^ 2 - eta ^ 2) := by
      dsimp only [θ]; ring
    have h2 : 0 < L' ^ 2 - eta ^ 2 := sub_pos.2 (sq_lt_sq' (by linarith only [heta, hL'_gt_eta])
      hL'_gt_eta)
    rw [h1]; positivity
  have hθ_lt_one : θ < 1 := by
    have hk_sq : kappa * L' ^ 2 < eta := (lt_div_iff₀ (sq_pos_of_pos hL'_pos)).1 hk_lt_eta_div
    have h1 : θ - 1 = kappa * (kappa * L' ^ 2 - 2 * eta) := by dsimp only [θ]; ring
    nlinarith only [h1, hk_pos, hk_sq, heta]
  refine ⟨θ, ⟨hθ_pos, hθ_lt_one⟩, fun f g u_min hu_min_ball hu_min u0 hu0_ball ↦ ?_⟩
  have hu_min_B : u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.ball (0 : HpSpace d R p) M :=
    ⟨hu_min_ball.1, Metric.ball_subset_ball (by linarith only [hM]) hu_min_ball.2⟩
  have hgrad0 : rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min = 0 :=
    rieszGradient_eq_zero_of_isMinOn_ball d R hR p hp lam beta r b eps0 eta hbeta hr hb F hF
      f g M u_min hu_min_B hu_min
  let uk := gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0
  have hstep : ∀ k : ℕ, ‖uk k - u_min‖ < 2 * M / 3 ∧
      ‖uk k - u_min‖ ≤ (Real.sqrt θ) ^ k * ‖u0 - u_min‖ := by
    intro k; induction k with
    | zero =>
      have h0_norm : ‖u0‖ < M / 3 := mem_ball_zero_iff.1 hu0_ball.2
      have hm_norm : ‖u_min‖ < M / 3 := mem_ball_zero_iff.1 hu_min_ball.2
      have hk0 : uk 0 = u0 := gradientDescentSeq_zero d R hR p hp lam beta r b eps0 eta F hF hr hb
        hbeta kappa u0
      refine ⟨?_, ?_⟩
      · rw [hk0]
        exact ((norm_sub_le u0 u_min).trans_lt (add_lt_add h0_norm hm_norm)).trans_eq (by ring)
      · rw [hk0]; simp
    | succ k ih =>
      have huk_adm : uk k ∈ admissibleSet d R hR p hp f g :=
        gradientDescentSeq_mem_admissibleSet d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta
          kappa hu0_ball.1 k
      have huk_norm : ‖uk k‖ < M := by
        have hm_norm : ‖u_min‖ < M / 3 := mem_ball_zero_iff.1 hu_min_ball.2
        simpa only [sub_add_cancel] using
          ((norm_add_le (uk k - u_min) u_min).trans_lt (add_lt_add ih.1 hm_norm)).trans_eq (by ring)
      have huk_cl : uk k ∈
          admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M :=
        ⟨huk_adm, mem_closedBall_zero_iff.2 huk_norm.le⟩
      have hu_min_cl : u_min ∈ admissibleSet d R hR p hp f g ∩
          Metric.closedBall (0 : HpSpace d R p) M :=
        ⟨hu_min_ball.1, ball_subset_closedBall hu_min_B.2⟩
      let g_k : HpSpace d R p :=
        (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta (uk k) : HpSpace d R p) -
        (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min : HpSpace d R p)
      have hdiff_eq : uk (k + 1) - u_min = (uk k - u_min) - kappa • g_k := by
        change uk k - kappa • (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta
          (uk k) : HpSpace d R p) - u_min = _
        have hrg0 : (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min :
            HpSpace d R p) = 0 := by rw [hgrad0]; rfl
        dsimp only [g_k]; rw [hrg0, sub_zero]; module
      have hmono := (hconv lam hlam eta heta f g u_min hu_min_cl (uk k) huk_cl).2.2
      have hinner : eta * ‖uk k - u_min‖ ^ 2 ≤ ⟪uk k - u_min, g_k⟫_ℝ := by
        rw [real_inner_comm]
        linarith only [hmono,
          (by positivity : 0 ≤ C * ‖toH1L d R p (by omega) (uk k - u_min)‖ ^ 2)]
      have hgk_norm : ‖g_k‖ ≤ L' * ‖uk k - u_min‖ := by
        have h1 : ‖rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta (uk k) -
            rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min‖ ≤
            L * ‖uk k - u_min‖ := hlip (uk k) huk_cl.2 u_min hu_min_cl.2
        exact h1.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
      have hsq : ‖uk (k + 1) - u_min‖ ^ 2 ≤ θ * ‖uk k - u_min‖ ^ 2 := by
        rw [hdiff_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hk_pos.le]
        have hgk_sq : ‖g_k‖ ^ 2 ≤ L' ^ 2 * ‖uk k - u_min‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hgk_norm 2).trans_eq (by ring)
        have hmain : ‖uk k - u_min‖ ^ 2 - 2 * (kappa * ⟪uk k - u_min, g_k⟫_ℝ) +
            (kappa * ‖g_k‖) ^ 2 ≤
            ‖uk k - u_min‖ ^ 2 - 2 * kappa * (eta * ‖uk k - u_min‖ ^ 2) +
            kappa ^ 2 * (L' ^ 2 * ‖uk k - u_min‖ ^ 2) := by
          nlinarith only [hk_pos, hinner, hgk_sq]
        exact hmain.trans_eq (by dsimp only [θ]; ring)
      have hstep_norm : ‖uk (k + 1) - u_min‖ ≤ Real.sqrt θ * ‖uk k - u_min‖ := by
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hθ_pos.le,
          Real.sqrt_sq (norm_nonneg _)] at h1
      have hsqrt_lt : Real.sqrt θ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hθ_lt_one)
      have hlt_bd : ‖uk (k + 1) - u_min‖ < 2 * M / 3 := by
        by_cases hz : ‖uk k - u_min‖ = 0
        · rw [hz, mul_zero] at hstep_norm; linarith only [hM, hstep_norm]
        · have hpos : 0 < ‖uk k - u_min‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          exact hstep_norm.trans_lt ((mul_lt_of_lt_one_left hpos hsqrt_lt).trans ih.1)
      refine ⟨hlt_bd, hstep_norm.trans ?_⟩
      calc Real.sqrt θ * ‖uk k - u_min‖
          ≤ Real.sqrt θ * ((Real.sqrt θ) ^ k * ‖u0 - u_min‖) :=
            mul_le_mul_of_nonneg_left ih.2 (Real.sqrt_nonneg _)
        _ = (Real.sqrt θ) ^ (k + 1) * ‖u0 - u_min‖ := by rw [pow_succ']; ring
  refine ⟨fun k ↦ ⟨gradientDescentSeq_mem_admissibleSet d R hR p hp lam beta r b eps0 eta F hF
      hr hb hbeta kappa hu0_ball.1 k, mem_ball_zero_iff.2 ?_⟩, fun k _ ↦ ?_⟩
  · have hm_norm : ‖u_min‖ < M / 3 := mem_ball_zero_iff.1 hu_min_ball.2
    simpa only [sub_add_cancel] using
      ((norm_add_le (uk k - u_min) u_min).trans_lt (add_lt_add (hstep k).1 hm_norm)).trans_eq
        (by ring)
  · have hpow : (Real.sqrt θ) ^ k = θ ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (θ ^ ((1 : ℝ) / 2)) k,
        ← Real.rpow_mul hθ_pos.le]
      congr 1; ring
    exact hpow ▸ (hstep k).2

private lemma theorem4_2_counterexample_witness (d : ℕ) [NeZero d] (hd : d = 1) (R : ℝ)
    (hR1 : R = 1) (hR : 0 < R) (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    ∃ w : HpSpace d R p, w ≠ 0 ∧ w ∈ testSubspace d R hR p hp := by
  let φ : Vec d → ℝ := fun x ↦ (1 - x 0) ^ 2 * (1 + x 0)
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    ((contDiff_const.sub (EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ).contDiff).pow 2).mul
      (contDiff_const.add (EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ).contDiff)
  obtain ⟨w_wkp, hw_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := cubeOpen d R) (p := 2) p
    isOpen_univ (hφ_cd.of_le (by simp)).contDiffOn (isCompact_cubeClosed d R)
    (cubeOpen_subset_cubeClosed d R) (Set.subset_univ _)
  let w : HpSpace d R p := ⟨w_wkp⟩
  have hw_eqOn_open : EqOn (sobolevC2Rep d R hR p hp w) φ (cubeOpen d R : Set (Vec d)) :=
    Measure.eqOn_open_of_ae_eq ((sobolevC2Rep_ae_eq_value d R hR p hp w).trans hw_ae)
      (cubeOpen d R).isOpen ((contDiffOn_sobolevC2Rep d R hR p hp w).continuousOn.mono
        (cubeOpen_subset_cubeClosed d R)) hφ_cd.continuous.continuousOn
  have hw_eqOn_cl : EqOn (sobolevC2Rep d R hR p hp w) φ (cubeClosed d R) :=
    hw_eqOn_open.of_subset_closure (contDiffOn_sobolevC2Rep d R hR p hp w).continuousOn
      hφ_cd.continuous.continuousOn (cubeOpen_subset_cubeClosed d R)
      (closure_cubeOpen_eq d hR).symm.subset
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h0 : sobolevC2Rep d R hR p hp w 0 = φ 0 :=
      hw_eqOn_cl (cubeOpen_subset_cubeClosed d R (zero_mem_cubeOpen d hR))
    have h1 : sobolevC2Rep d R hR p hp w 0 = 0 := by rw [hw0, map_zero]; rfl
    have h2 : φ 0 = 1 := by simp [φ]
    linarith only [h0, h1, h2]
  have hw_mem : w ∈ testSubspace d R hR p hp := by
    rw [mem_testSubspace_iff]; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [frontier_cubeOpen_eq d hR] at hx
      rw [hw_eqOn_cl hx.1]; dsimp only [φ]
      have hnot : ¬ x 0 ∈ Ioo (-R) R := fun ho ↦ hx.2 fun i ↦ by
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst hi; exact ho
      have hx0 : x 0 = -1 ∨ x 0 = 1 := by
        have hcl := hx.1 0; rw [mem_Icc, hR1] at hcl; rw [mem_Ioo, hR1] at hnot; push Not at hnot
        by_cases hlt : -1 < x 0
        · exact Or.inr (le_antisymm hcl.2 (hnot hlt))
        · exact Or.inl (le_antisymm (not_lt.1 hlt) hcl.1)
      rcases hx0 with h1 | h1 <;> simp [h1]
    · have hfd_eq : fderivWithin ℝ (sobolevC2Rep d R hR p hp w) (cubeClosed d R) x =
          fderivWithin ℝ φ (cubeClosed d R) x :=
        fderivWithin_congr hw_eqOn_cl (hw_eqOn_cl hx.1)
      have hfd_φ : fderivWithin ℝ φ (cubeClosed d R) x = fderiv ℝ φ x :=
        (hφ_cd.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_cubeClosed d hR x hx.1)
      rw [partialZWithin_def, hfd_eq, hfd_φ]
      let e : Vec d := EuclideanSpace.single (zIdx d) (1 : ℝ)
      have hlin : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hfd : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • e) := by
        simpa using (hφ_cd.differentiable (by simp) x).hasFDerivAt
      have hd_lhs : HasDerivAt (φ ∘ fun t : ℝ ↦ x + t • e) (fderiv ℝ φ x e) 0 :=
        hfd.comp_hasDerivAt (0 : ℝ) hlin
      have hzd : zIdx d = (0 : Fin d) := Fin.ext (by simp [zIdx, hd])
      have hx0 : x 0 = 1 := by simpa [hzd, hR1] using hx.2
      have hslice : (φ ∘ fun t : ℝ ↦ x + t • e) = fun t : ℝ ↦ t ^ 2 * (2 + t) := by
        ext t; dsimp only [Function.comp_apply, φ]
        have hcoord : (x + t • e) 0 = 1 + t := by
          dsimp only [e]; rw [hzd]; simp [hx0]
        rw [hcoord]; ring
      have hd_rhs : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (2 + t)) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add 2
        simpa [Pi.mul_def] using h1.mul h2
      exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq (Eventually.of_forall (congrFun hslice)))
  exact ⟨w, hw_ne, hw_mem⟩

private lemma theorem4_2_counterexample_core (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 M : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (hM_half : 1 / 2 < M / 3) (F : Vec d → ℝ → Vec d → ℝ) (hF_eq : F = fun _ _ _ ↦ 0)
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2)
      (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (w : HpSpace d R p) (hw_ne : w ≠ 0) (hw_mem : w ∈ testSubspace d R hR p hp) :
    ∃ lam > (1 : ℝ), ∃ C > (0 : ℝ),
      (∀ u ∈ admissibleSet d R hR p hp 0 0 ∩ Metric.closedBall (0 : HpSpace d R p) M,
       ∀ v ∈ admissibleSet d R hR p hp 0 0 ∩ Metric.closedBall (0 : HpSpace d R p) M,
        ∀ eta > 0,
          costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
      ∀ kappa > 0, ∃ eta > 0, ∃ u0 ∈ admissibleSet d R hR p hp 0 0 ∩
          Metric.ball (0 : HpSpace d R p) (M / 3),
        (0 : HpSpace d R p) ∈ admissibleSet d R hR p hp 0 0 ∩
          Metric.ball (0 : HpSpace d R p) (M / 3) ∧
        (∀ v : HpSpace d R p,
          costFunctional d R hR p hp lam beta r b eps0 eta F 0 ≤
            costFunctional d R hR p hp lam beta r b eps0 eta F v) ∧
        u0 ≠ 0 ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          θ ^ ((1 : ℝ) / 2) * ‖u0 - 0‖ <
            ‖gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 -
                0‖ := by
  have hM : 0 < M := by linarith only [hM_half]
  obtain ⟨lam₀, hlam₀, C, hC, hconv⟩ := convexification_strong_convexity_uniform d R hR p hp
    beta r b eps0 hbeta hr hb heps0 F hF M hM
  let lam := lam₀ + 1
  have hlam : lam₀ < lam := lt_add_one lam₀
  have hlam1 : 1 < lam := hlam₀.trans hlam
  refine ⟨lam, hlam1, C, hC, fun u hu v hv eta heta ↦ (hconv lam hlam eta heta 0 0 u hu v hv).1,
    fun kappa hkappa ↦ ?_⟩
  let eta : ℝ := 2 / kappa
  have heta : 0 < eta := div_pos two_pos hkappa
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let u0 : HpSpace d R p := (1 / (2 * ‖w‖)) • w
  have hu0_norm : ‖u0‖ = 1 / 2 := by
    dsimp only [u0]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hw_pos.ne']
  have hu0_ne : u0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu0_norm; norm_num at hu0_norm
  have hu0_test : u0 ∈ testSubspace d R hR p hp := (testSubspace d R hR p hp).smul_mem _ hw_mem
  have hu0_mem : u0 ∈ admissibleSet d R hR p hp 0 0 ∩ Metric.ball (0 : HpSpace d R p) (M / 3) :=
    ⟨mem_admissibleSet_iff.2 (mem_testSubspace_iff.1 hu0_test),
      mem_ball_zero_iff.2 (by rw [hu0_norm]; exact hM_half)⟩
  have h0_mem : (0 : HpSpace d R p) ∈
      admissibleSet d R hR p hp 0 0 ∩ Metric.ball (0 : HpSpace d R p) (M / 3) :=
    ⟨mem_admissibleSet_iff.2 (mem_testSubspace_iff.1 (testSubspace d R hR p hp).zero_mem),
      mem_ball_zero_iff.2 (by rw [norm_zero]; linarith)⟩
  have h0_min : ∀ v : HpSpace d R p,
      costFunctional d R hR p hp lam beta r b eps0 eta F 0 ≤
        costFunctional d R hR p hp lam beta r b eps0 eta F v := fun v ↦ by
    have hJ0 : costFunctional d R hR p hp lam beta r b eps0 eta F 0 = 0 := by
      have h0_pde : ∀ x ∈ (cubeOpen d R : Set (Vec d)),
          -eps0 * Δ (sobolevC2Rep d R hR p hp (0 : HpSpace d R p)) x +
            F x (sobolevC2Rep d R hR p hp 0 x)
              (gradient (sobolevC2Rep d R hR p hp 0) x) = 0 := fun x _ ↦ by
        have hzero : (sobolevC2Rep d R hR p hp (0 : HpSpace d R p) : Vec d → ℝ) = fun _ ↦ 0 := by
          ext _; simp [map_zero]
        rw [hzero, hF_eq, laplacian_const]; simp
      rw [(costFunctional_and_deriv_of_pde d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta 0
        h0_pde).1, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [hJ0]
    exact costFunctional_nonneg d R hR p hp lam beta r b eps0 eta heta.le F v
  refine ⟨eta, heta, u0, hu0_mem, h0_mem, h0_min, hu0_ne, fun θ hθ ↦ ?_⟩
  let g0 := rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u0
  have hinner_g0 : 2 * eta * ‖u0‖ ^ 2 ≤ ⟪(g0 : HpSpace d R p), u0⟫_ℝ := by
    have hr_eq : ⟪(g0 : HpSpace d R p), u0⟫_ℝ =
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u0 u0 :=
      inner_rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u0
        ⟨u0, hu0_test⟩
    rw [hr_eq, costFunctionalDeriv_eq_costResidual]
    have hint_nn : 0 ≤ ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F u0 x * costLinResidual d R hR p hp eps0 F u0 u0 x := by
      refine setIntegral_nonneg (cubeOpen d R).isOpen.measurableSet fun x _ ↦ ?_
      have hres_eq : costResidual d R hR p hp eps0 F u0 x =
          -eps0 * Δ (sobolevC2Rep d R hR p hp u0) x := by
        rw [costResidual_apply, hF_eq]; ring
      have hlin_eq : costLinResidual d R hR p hp eps0 F u0 u0 x =
          -eps0 * Δ (sobolevC2Rep d R hR p hp u0) x := by
        have hg0 : gradient (fun q : Vec d ↦ F x (sobolevC2Rep d R hR p hp u0 x) q)
            (gradient (sobolevC2Rep d R hR p hp u0) x) = 0 := by
          rw [hF_eq]; simp [gradient]
        have hd0 : deriv (fun t : ℝ ↦ F x t (gradient (sobolevC2Rep d R hR p hp u0) x))
            (sobolevC2Rep d R hR p hp u0 x) = 0 := by
          rw [hF_eq]; simp
        rw [costLinResidual_apply, hg0, hd0, zero_mul, add_zero, inner_zero_left, add_zero]
      rw [hres_eq, hlin_eq, mul_assoc]
      exact mul_nonneg (carlemanWeight_pos d lam beta r b x).le (mul_self_nonneg _)
    rw [real_inner_self_eq_norm_sq]
    linarith only [hint_nn]
  have hcs : 3 * ‖u0‖ ^ 2 ≤
      ‖gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 - 0‖ *
        ‖u0‖ := by
    have h1 : ⟪gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 -
          0, u0⟫_ℝ ≤ -3 * ‖u0‖ ^ 2 := by
      rw [sub_zero, gradientDescentSeq_succ, gradientDescentSeq_zero, inner_sub_left,
        real_inner_self_eq_norm_sq u0, real_inner_smul_left]
      have hke : kappa * eta = 2 := by dsimp only [eta]; field_simp [hkappa.ne']
      nlinarith only [hinner_g0, hkappa, hke]
    have h2_neg : 3 * ‖u0‖ ^ 2 ≤
        -⟪gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 - 0,
            u0⟫_ℝ := by
      linarith only [h1]
    have h2 : 3 * ‖u0‖ ^ 2 ≤
        |⟪gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 - 0,
            u0⟫_ℝ| :=
      h2_neg.trans (neg_le_abs _)
    exact h2.trans (abs_real_inner_le_norm _ _)
  have hu0_pos : 0 < ‖u0‖ := by rw [hu0_norm]; norm_num
  have h3 : 3 * ‖u0‖ ≤
      ‖gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 - 0‖ :=
    le_of_mul_le_mul_right (by nlinarith only [hcs]) hu0_pos
  have hθ_lt : θ ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one hθ.1.le hθ.2 (by norm_num)
  rw [sub_zero]
  nlinarith only [hθ_lt, hu0_pos, h3]

/-- **Erratum witness for Theorem 4.2 (`\label{thm 4.2}`, line 960)**:
Theorem 4.2 states that $\kappa_0 \in (0, 1)$ depends only on
$(\lambda, \beta, R, r, b, d, M, \epsilon_0)$, omitting $\eta$ (and $F$). For fixed admissible
parameters $(d = 1, R = 1, p = 4, \beta = 2, r = 3, b = 5, \epsilon_0 = 1, M = 3, F = 0,
f = 0, g = 0)$ and $\lambda > \lambda_0$, for every $\kappa > 0$ choosing $\eta = 2 / \kappa > 0$
produces a nonzero $u_0 \in H_0 \cap B(M/3)$ (with $u_{\min} = 0$) whose first gradient-descent
iterate satisfies $3 \|u_0\| \le \|u^{(1)} - u_{\min}\|$, refuting `\eqref{4.1313}` for every
$\theta \in (0, 1)$. -/
theorem theorem4_2_step_size_depends_on_eta_counterexample :
    let d : ℕ := 1
    let R : ℝ := 1
    let p : ℕ := 4
    let beta : ℝ := 2
    let r : ℝ := 3
    let b : ℝ := 5
    let eps0 : ℝ := 1
    let M : ℝ := 3
    let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 0
    have hR : (0 : ℝ) < R := one_pos
    have hp : Nat.ceil ((d : ℝ) / 2) + 2 < p := by
      have hceil : Nat.ceil ((d : ℝ) / 2) ≤ 1 := Nat.ceil_le.2 (by norm_num [d])
      dsimp only [p]; omega
    have hbeta : (1 : ℝ) < beta := by norm_num [beta]
    have hr : R + 1 < r := by norm_num [R, r]
    have hb : R + r < b := by norm_num [R, r, b]
    have hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ) := contDiffOn_const
    ∃ lam > (1 : ℝ), ∃ C > (0 : ℝ),
      (∀ u ∈ admissibleSet d R hR p hp 0 0 ∩ Metric.closedBall (0 : HpSpace d R p) M,
       ∀ v ∈ admissibleSet d R hR p hp 0 0 ∩ Metric.closedBall (0 : HpSpace d R p) M,
        ∀ eta > 0,
          costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
      ∀ kappa > 0, ∃ eta > 0, ∃ u0 ∈ admissibleSet d R hR p hp 0 0 ∩
          Metric.ball (0 : HpSpace d R p) (M / 3),
        (0 : HpSpace d R p) ∈ admissibleSet d R hR p hp 0 0 ∩
          Metric.ball (0 : HpSpace d R p) (M / 3) ∧
        (∀ v : HpSpace d R p,
          costFunctional d R hR p hp lam beta r b eps0 eta F 0 ≤
            costFunctional d R hR p hp lam beta r b eps0 eta F v) ∧
        u0 ≠ 0 ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          θ ^ ((1 : ℝ) / 2) * ‖u0 - 0‖ <
            ‖gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 1 -
                0‖ := by
  intro d R p beta r b eps0 M F hR hp hbeta hr hb hF
  obtain ⟨w, hw_ne, hw_mem⟩ := theorem4_2_counterexample_witness d rfl R rfl hR p hp
  exact theorem4_2_counterexample_core d R hR p hp beta r b eps0 M hbeta hr hb one_pos
    (by dsimp only [M]; norm_num) F rfl hF w hw_ne hw_mem

end GradientDescent

/-! ### Section 4.8: Noise Stability (Theorem 4.3) and Combined Convergence Bound -/

section NoiseStability

private lemma add_mem_admissibleSet_of_err {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R) {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} {fStar gStar fDelta gDelta : Vec d → ℝ}
    {u e : HpSpace d R p} (hu : u ∈ admissibleSet d R hR p hp fStar gStar)
    (he_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)),
      sobolevC2Rep d R hR p hp e x = fDelta x - fStar x)
    (he_gz : ∀ x ∈ gammaPlus d R,
      partialZWithin d R (sobolevC2Rep d R hR p hp e) x = gDelta x - gStar x) :
    u + e ∈ admissibleSet d R hR p hp fDelta gDelta := by
  rw [mem_admissibleSet_iff] at hu ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [map_add, hu.1 x hx, he_bdry x hx]
  · have hd (w : HpSpace d R p) :=
      ((contDiffOn_sobolevC2Rep d R hR p hp w).differentiableOn (by norm_num)) x hx.1
    simp only [partialZWithin_def, map_add,
      fderivWithin_add (uniqueDiffOn_cubeClosed d hR x hx.1) (hd u) (hd e), add_apply]
    have hu2 := hu.2 x hx; have he2 := he_gz x hx
    rw [partialZWithin_def] at hu2 he2; linarith only [hu2, he2]

private lemma noisy_stability_core (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heta : 0 < eta)
    (F : Vec d → ℝ → Vec d → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2)
      (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M C_conv C_base delta : ℝ) (hC_conv : 0 < C_conv)
    (fStar gStar fDelta gDelta : Vec d → ℝ) (errFunc u_eps0 u_min : HpSpace d R p)
    (herr_norm : ‖errFunc‖ ≤ delta)
    (herr_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)),
      sobolevC2Rep d R hR p hp errFunc x = fDelta x - fStar x)
    (herr_gz : ∀ x ∈ gammaPlus d R,
      partialZWithin d R (sobolevC2Rep d R hR p hp errFunc) x = gDelta x - gStar x)
    (hu_eps0_mem : u_eps0 ∈ admissibleSet d R hR p hp fStar gStar ∩
      Metric.ball (0 : HpSpace d R p) (M - delta))
    (hconv : ∀ u ∈ admissibleSet d R hR p hp fDelta gDelta ∩
        Metric.closedBall (0 : HpSpace d R p) M,
      ∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩ Metric.closedBall (0 : HpSpace d R p) M,
        costFunctional d R hR p hp lam beta r b eps0 eta F v -
          costFunctional d R hR p hp lam beta r b eps0 eta F u -
          costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
        C_conv * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2)
    (hu_min_mem : u_min ∈ admissibleSet d R hR p hp fDelta gDelta ∩
      Metric.closedBall (0 : HpSpace d R p) M)
    (hu_min : ∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩
        Metric.closedBall (0 : HpSpace d R p) M,
      costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
        costFunctional d R hR p hp lam beta r b eps0 eta F v)
    (hJ_bound : costFunctional d R hR p hp lam beta r b eps0 eta F (u_eps0 + errFunc) ≤
      2 * eta * ‖u_eps0‖ ^ 2 + (C_base + |eta| + max eta 1) * delta ^ 2) :
    ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ^ 2 ≤
      max (4 / C_conv) (2 * (C_base + |eta| + max eta 1) / C_conv + 2) *
        (eta * ‖u_eps0‖ ^ 2 + delta ^ 2) := by
  let u_pert : HpSpace d R p := u_eps0 + errFunc
  have hu_eps0_norm : ‖u_eps0‖ < M - delta := mem_ball_zero_iff.1 hu_eps0_mem.2
  have hu_pert_cl : u_pert ∈ admissibleSet d R hR p hp fDelta gDelta ∩
      Metric.closedBall (0 : HpSpace d R p) M := by
    refine ⟨add_mem_admissibleSet_of_err hR hu_eps0_mem.1 herr_bdry herr_gz,
      mem_closedBall_zero_iff.2 ?_⟩
    exact ((norm_add_le u_eps0 errFunc).trans (add_le_add hu_eps0_norm.le herr_norm)).trans
      (by linarith only)
  have hvar : 0 ≤ costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min
      (u_pert - u_min) :=
    minimizer_costFunctionalDeriv_nonneg d R hR p hp lam beta r b eps0 eta hbeta hr hb F hF
      fDelta gDelta M u_min hu_min_mem hu_min hu_pert_cl
  have hsc := hconv u_min hu_min_mem u_pert hu_pert_cl
  have hJmin_nn : 0 ≤ costFunctional d R hR p hp lam beta r b eps0 eta F u_min :=
    costFunctional_nonneg d R hR p hp lam beta r b eps0 eta heta.le F u_min
  have hpert_h1 : C_conv * ‖toH1L d R p (by omega) (u_pert - u_min)‖ ^ 2 ≤
      costFunctional d R hR p hp lam beta r b eps0 eta F u_pert := by
    linarith only [hsc, hvar, hJmin_nn, (by positivity : 0 ≤ eta * ‖u_pert - u_min‖ ^ 2)]
  have hdiff_h1 : ‖toH1L d R p (by omega) (u_pert - u_min)‖ ^ 2 ≤
      (1 / C_conv) * (2 * eta * ‖u_eps0‖ ^ 2 + (C_base + |eta| + max eta 1) * delta ^ 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hC_conv]
    linarith only [hpert_h1, hJ_bound]
  have hsplit : toH1L d R p (by omega) (u_min - u_eps0) =
      toH1L d R p (by omega) errFunc - toH1L d R p (by omega) (u_pert - u_min) := by
    rw [← map_sub]; congr 1; dsimp only [u_pert]; module
  have htri : ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ^ 2 ≤
      2 * ‖toH1L d R p (by omega) (u_pert - u_min)‖ ^ 2 +
        2 * ‖toH1L d R p (by omega) errFunc‖ ^ 2 := by
    rw [hsplit]
    have hnorm : ‖toH1L d R p (by omega) errFunc - toH1L d R p (by omega) (u_pert - u_min)‖ ≤
        ‖toH1L d R p (by omega) errFunc‖ + ‖toH1L d R p (by omega) (u_pert - u_min)‖ :=
      norm_sub_le _ _
    have hsq : ‖toH1L d R p (by omega) errFunc - toH1L d R p (by omega) (u_pert - u_min)‖ ^ 2 ≤
        (‖toH1L d R p (by omega) errFunc‖ + ‖toH1L d R p (by omega) (u_pert - u_min)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsq, sq_nonneg (‖toH1L d R p (by omega) errFunc‖ -
      ‖toH1L d R p (by omega) (u_pert - u_min)‖)]
  have herr_h1 : ‖toH1L d R p (by omega) errFunc‖ ^ 2 ≤ delta ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_toH1L_le d R p (by omega) errFunc).trans herr_norm) 2
  let K_d := C_base + |eta| + max eta 1
  let C_out := max (4 / C_conv) (2 * K_d / C_conv + 2)
  have hc1 : 4 / C_conv ≤ C_out := le_max_left _ _
  have hc2 : 2 * K_d / C_conv + 2 ≤ C_out := le_max_right _ _
  have hmain : ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ^ 2 ≤
      (4 / C_conv) * (eta * ‖u_eps0‖ ^ 2) + (2 * K_d / C_conv + 2) * delta ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_h1 zero_le_two
    have hmul_eq : 2 * (1 / C_conv * (2 * eta * ‖u_eps0‖ ^ 2 +
          (C_base + |eta| + max eta 1) * delta ^ 2)) =
        (4 / C_conv) * (eta * ‖u_eps0‖ ^ 2) + (2 * K_d / C_conv) * delta ^ 2 := by
      dsimp only [K_d]; ring
    linarith only [htri, hmul, herr_h1, hmul_eq]
  have hp1 : (4 / C_conv) * (eta * ‖u_eps0‖ ^ 2) ≤ C_out * (eta * ‖u_eps0‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hp2 : (2 * K_d / C_conv + 2) * delta ^ 2 ≤ C_out * delta ^ 2 :=
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
  exact hmain.trans ((add_le_add hp1 hp2).trans_eq (by ring))

/-- **Theorem 4.3 (`\label{thm 4.3}`, `\eqref{4.1717}`)**: For any $\lambda, \beta$ satisfying the
strong convexity bound `\eqref{convex}` on $H^\delta \cap \overline{B(M)}$ and any $\eta > 0$, if
$\mathcal{E} \in H^p(\Omega)$ satisfies $\|\mathcal{E}\|_{H^p(\Omega)} \le \delta$ and bridges
the boundary data $(f^\delta - f^*, g^\delta - g^*)$, $u^{\epsilon_0} \in H^* \cap B(M - \delta)$
solves the viscous PDE in $\Omega$, and $u^\delta_{\min}$ minimizes $J_{\lambda,\beta,\eta}$ on
$H^\delta \cap \overline{B(M)}$, then
$\|u^\delta_{\min} - u^{\epsilon_0}\|_{H^1(\Omega)}^2 \le
C(\eta \|u^{\epsilon_0}\|_{H^p(\Omega)}^2 + \delta^2)$
with $C$ independent of $\delta$, $\mathcal{E}$, $u^{\epsilon_0}$, and $u^\delta_{\min}$. -/
theorem noisy_minimizer_stability (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heta : 0 < eta)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M C_conv : ℝ) (hM : 0 < M) (hC_conv : 0 < C_conv) :
    ∃ C > 0, ∀ (delta : ℝ), 0 < delta →
      ∀ (fStar gStar fDelta gDelta : EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (errFunc u_eps0 u_min : HpSpace d R p),
        ‖errFunc‖ ≤ delta →
        (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          sobolevC2Rep d R hR p hp errFunc x = fDelta x - fStar x) →
        (∀ x ∈ gammaPlus d R,
          partialZWithin d R (sobolevC2Rep d R hR p hp errFunc) x = gDelta x - gStar x) →
        u_eps0 ∈ admissibleSet d R hR p hp fStar gStar ∩
          Metric.ball (0 : HpSpace d R p) (M - delta) →
        (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          -eps0 * Δ (sobolevC2Rep d R hR p hp u_eps0) x +
            F x (sobolevC2Rep d R hR p hp u_eps0 x)
              (gradient (sobolevC2Rep d R hR p hp u_eps0) x) = 0) →
        (∀ u ∈ admissibleSet d R hR p hp fDelta gDelta ∩ Metric.closedBall (0 : HpSpace d R p) M,
         ∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩ Metric.closedBall (0 : HpSpace d R p) M,
          costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C_conv * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) →
        u_min ∈ admissibleSet d R hR p hp fDelta gDelta ∩
          Metric.closedBall (0 : HpSpace d R p) M →
        (∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩
            Metric.closedBall (0 : HpSpace d R p) M,
          costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
            costFunctional d R hR p hp lam beta r b eps0 eta F v) →
        ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ^ 2 ≤ C * (eta * ‖u_eps0‖ ^ 2 + delta ^ 2) := by
  obtain ⟨C_base, hC_base, htaylor⟩ := costFunctional_taylor_bound d R hR p hp lam beta r b eps0
    eta F hF hr hb hbeta M hM.le
  refine ⟨max (4 / C_conv) (2 * (C_base + |eta| + max eta 1) / C_conv + 2), by positivity,
    fun delta hdelta fStar gStar fDelta gDelta errFunc u_eps0 u_min herr_norm herr_bdry herr_gz
      hu_eps0_mem hu_eps0_pde hconv hu_min_mem hu_min ↦ ?_⟩
  have hu_eps0_norm : ‖u_eps0‖ < M - delta := mem_ball_zero_iff.1 hu_eps0_mem.2
  have hu_eps0_cl : u_eps0 ∈ Metric.closedBall (0 : HpSpace d R p) M :=
    mem_closedBall_zero_iff.2 (by linarith only [hu_eps0_norm, hdelta])
  have hu_pert_cl : u_eps0 + errFunc ∈ Metric.closedBall (0 : HpSpace d R p) M :=
    mem_closedBall_zero_iff.2 ((norm_add_le u_eps0 errFunc).trans
      (by linarith only [hu_eps0_norm, herr_norm]))
  have hqt := htaylor u_eps0 hu_eps0_cl (u_eps0 + errFunc) hu_pert_cl
  rw [add_sub_cancel_left] at hqt
  have hqt_up : costFunctional d R hR p hp lam beta r b eps0 eta F (u_eps0 + errFunc) ≤
      costFunctional d R hR p hp lam beta r b eps0 eta F u_eps0 +
      costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_eps0 errFunc +
      (C_base + |eta|) * ‖errFunc‖ ^ 2 := by
    linarith only [(abs_le.1 hqt).2]
  have hpde := costFunctional_and_deriv_of_pde d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta
    u_eps0 hu_eps0_pde
  have hyoung : 2 * eta * ⟪u_eps0, errFunc⟫_ℝ ≤ eta * ‖u_eps0‖ ^ 2 + eta * delta ^ 2 := by
    have hcs : ⟪u_eps0, errFunc⟫_ℝ ≤ ‖u_eps0‖ * ‖errFunc‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h2 : 2 * ‖u_eps0‖ * ‖errFunc‖ ≤ ‖u_eps0‖ ^ 2 + ‖errFunc‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖u_eps0‖ - ‖errFunc‖)]
    have h3 : ‖errFunc‖ ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr_norm 2
    nlinarith only [heta, hcs, h2, h3]
  have hrem_bd : (C_base + |eta|) * ‖errFunc‖ ^ 2 ≤ (C_base + |eta|) * delta ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) herr_norm 2) (by positivity)
  have hJ_bound : costFunctional d R hR p hp lam beta r b eps0 eta F (u_eps0 + errFunc) ≤
      2 * eta * ‖u_eps0‖ ^ 2 + (C_base + |eta| + max eta 1) * delta ^ 2 := by
    rw [hpde.1, hpde.2 errFunc] at hqt_up
    have hme : eta ≤ max eta 1 := le_max_left _ _
    nlinarith only [hqt_up, hyoung, hrem_bd, mul_le_mul_of_nonneg_right hme (sq_nonneg delta)]
  exact noisy_stability_core d R hR p hp lam beta r b eps0 eta hbeta hr hb heta F hF M C_conv
    C_base delta hC_conv fStar gStar fDelta gDelta errFunc u_eps0 u_min herr_norm herr_bdry herr_gz
    hu_eps0_mem hconv hu_min_mem hu_min hJ_bound

/-- **Uniform-in-`eta` version of Theorem 4.3 (`\label{thm 4.3}`)**: for $\eta \in (0, 1]$, the
stability constant $C > 0$ in `\eqref{4.1717}` is independent of both $\eta \in (0, 1]$ and
$\delta > 0$. -/
theorem noisy_minimizer_stability_uniform (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M C_conv : ℝ) (hM : 0 < M) (hC_conv : 0 < C_conv) :
    ∃ C > 0, ∀ eta ∈ Set.Ioc (0 : ℝ) 1, ∀ (delta : ℝ), 0 < delta →
      ∀ (fStar gStar fDelta gDelta : EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (errFunc u_eps0 u_min : HpSpace d R p),
        ‖errFunc‖ ≤ delta →
        (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          sobolevC2Rep d R hR p hp errFunc x = fDelta x - fStar x) →
        (∀ x ∈ gammaPlus d R,
          partialZWithin d R (sobolevC2Rep d R hR p hp errFunc) x = gDelta x - gStar x) →
        u_eps0 ∈ admissibleSet d R hR p hp fStar gStar ∩
          Metric.ball (0 : HpSpace d R p) (M - delta) →
        (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          -eps0 * Δ (sobolevC2Rep d R hR p hp u_eps0) x +
            F x (sobolevC2Rep d R hR p hp u_eps0 x)
              (gradient (sobolevC2Rep d R hR p hp u_eps0) x) = 0) →
        (∀ u ∈ admissibleSet d R hR p hp fDelta gDelta ∩ Metric.closedBall (0 : HpSpace d R p) M,
         ∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩ Metric.closedBall (0 : HpSpace d R p) M,
          costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C_conv * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) →
        u_min ∈ admissibleSet d R hR p hp fDelta gDelta ∩
          Metric.closedBall (0 : HpSpace d R p) M →
        (∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩
            Metric.closedBall (0 : HpSpace d R p) M,
          costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
            costFunctional d R hR p hp lam beta r b eps0 eta F v) →
        ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ^ 2 ≤ C * (eta * ‖u_eps0‖ ^ 2 + delta ^ 2) := by
  obtain ⟨C_base, hC_base, htaylor⟩ := costFunctional_taylor_bound d R hR p hp lam beta r b eps0
    0 F hF hr hb hbeta M hM.le
  refine ⟨max (4 / C_conv) (2 * (C_base + 2) / C_conv + 2), by positivity,
    fun eta heta delta hdelta fStar gStar fDelta gDelta errFunc u_eps0 u_min herr_norm herr_bdry
      herr_gz hu_eps0_mem hu_eps0_pde hconv hu_min_mem hu_min ↦ ?_⟩
  have heta0 : 0 < eta := heta.1
  have heta1 : eta ≤ 1 := heta.2
  have htaylor_eta : ∀ u ∈ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ v ∈ Metric.closedBall (0 : HpSpace d R p) M,
        |costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u)| ≤
          (C_base + |eta|) * ‖v - u‖ ^ 2 := fun u hu v hv ↦ by
    have h0 := htaylor u hu v hv
    have heq : costFunctional d R hR p hp lam beta r b eps0 eta F v -
        costFunctional d R hR p hp lam beta r b eps0 eta F u -
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) =
        (costFunctional d R hR p hp lam beta r b eps0 0 F v -
          costFunctional d R hR p hp lam beta r b eps0 0 F u -
          costFunctionalDeriv d R hR p hp lam beta r b eps0 0 F hF hr hb hbeta u (v - u)) +
        eta * ‖v - u‖ ^ 2 := by
      have hnorm : eta * ‖v‖ ^ 2 - eta * ‖u‖ ^ 2 - 2 * eta * ⟪u, v - u⟫_ℝ = eta * ‖v - u‖ ^ 2 := by
        rw [show ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 by
          simpa [add_sub_cancel] using norm_add_sq_real u (v - u)]
        ring
      rw [costFunctional_def, costFunctional_def, costFunctionalDeriv_eq_costResidual,
        costFunctional_def, costFunctional_def, costFunctionalDeriv_eq_costResidual]
      simp only [zero_mul, add_zero]
      linarith only [hnorm]
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_zero, add_zero] at h0
    rw [abs_mul, abs_sq]
    exact (add_le_add h0 le_rfl).trans_eq (by ring)
  have hu_eps0_norm : ‖u_eps0‖ < M - delta := mem_ball_zero_iff.1 hu_eps0_mem.2
  have hu_eps0_cl : u_eps0 ∈ Metric.closedBall (0 : HpSpace d R p) M :=
    mem_closedBall_zero_iff.2 (by linarith only [hu_eps0_norm, hdelta])
  have hu_pert_cl : u_eps0 + errFunc ∈ Metric.closedBall (0 : HpSpace d R p) M :=
    mem_closedBall_zero_iff.2 ((norm_add_le u_eps0 errFunc).trans
      (by linarith only [hu_eps0_norm, herr_norm]))
  have hqt := htaylor_eta u_eps0 hu_eps0_cl (u_eps0 + errFunc) hu_pert_cl
  rw [add_sub_cancel_left] at hqt
  have hqt_up : costFunctional d R hR p hp lam beta r b eps0 eta F (u_eps0 + errFunc) ≤
      costFunctional d R hR p hp lam beta r b eps0 eta F u_eps0 +
      costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_eps0 errFunc +
      (C_base + |eta|) * ‖errFunc‖ ^ 2 := by
    linarith only [(abs_le.1 hqt).2]
  have hpde := costFunctional_and_deriv_of_pde d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta
    u_eps0 hu_eps0_pde
  have hyoung : 2 * eta * ⟪u_eps0, errFunc⟫_ℝ ≤ eta ^ 2 * ‖u_eps0‖ ^ 2 + delta ^ 2 := by
    have hcs : ⟪u_eps0, errFunc⟫_ℝ ≤ ‖u_eps0‖ * ‖errFunc‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h2 : 2 * (eta * ‖u_eps0‖) * ‖errFunc‖ ≤ (eta * ‖u_eps0‖) ^ 2 + ‖errFunc‖ ^ 2 := by
      nlinarith only [sq_nonneg (eta * ‖u_eps0‖ - ‖errFunc‖)]
    have h3 : ‖errFunc‖ ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr_norm 2
    nlinarith only [heta0, hcs, h2, h3]
  have heta_sq : eta ^ 2 * ‖u_eps0‖ ^ 2 ≤ eta * ‖u_eps0‖ ^ 2 := by
    have : eta ^ 2 ≤ eta := by nlinarith only [heta0, heta1]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hrem_bd : (C_base + |eta|) * ‖errFunc‖ ^ 2 ≤ (C_base + |eta|) * delta ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) herr_norm 2) (by positivity)
  have hJ_bound : costFunctional d R hR p hp lam beta r b eps0 eta F (u_eps0 + errFunc) ≤
      2 * eta * ‖u_eps0‖ ^ 2 + (C_base + |eta| + max eta 1) * delta ^ 2 := by
    rw [hpde.1, hpde.2 errFunc] at hqt_up
    have hme : 1 ≤ max eta 1 := le_max_right _ _
    nlinarith only [hqt_up, hyoung, heta_sq, hrem_bd,
      mul_le_mul_of_nonneg_right hme (sq_nonneg delta)]
  have hcore := noisy_stability_core d R hR p hp lam beta r b eps0 eta hbeta hr hb heta0 F hF M
    C_conv C_base delta hC_conv fStar gStar fDelta gDelta errFunc u_eps0 u_min herr_norm herr_bdry
    herr_gz hu_eps0_mem hconv hu_min_mem hu_min hJ_bound
  have hmax_le : max eta 1 = 1 := max_eq_right heta1
  have habs_le : |eta| ≤ 1 := by rwa [abs_of_pos heta0]
  have hK_le : C_base + |eta| + max eta 1 ≤ C_base + 2 := by linarith only [hmax_le, habs_le]
  have hc_le : max (4 / C_conv) (2 * (C_base + |eta| + max eta 1) / C_conv + 2) ≤
      max (4 / C_conv) (2 * (C_base + 2) / C_conv + 2) := by
    apply max_le_max le_rfl
    have hdiv : 2 * (C_base + |eta| + max eta 1) / C_conv ≤ 2 * (C_base + 2) / C_conv :=
      div_le_div_of_nonneg_right (by linarith only [hK_le]) hC_conv.le
    linarith only [hdiv]
  exact hcore.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))

/-- **Combined noisy gradient descent convergence bound (Section 4, lines 1104--1109)**:
Combining Theorem 4.2 and Theorem 4.3, for $\lambda > \lambda_0$, $\eta \in (0, 1]$,
$\kappa \in (0, \kappa_0)$, noisy boundary data $(f^\delta, g^\delta)$ at noise level
$\delta > 0$, PDE solution $u^{\epsilon_0} \in H^* \cap B(M - \delta)$, noisy minimizer
$u^\delta_{\min} \in H^\delta \cap B(M/3)$, and initial iterate
$u^{(0)} \in H^\delta \cap B(M/3)$, for every $k \ge 1$,
$$\|u^{(k)} - u^{\epsilon_0}\|_{H^1(\Omega)} \le
  C\big(\sqrt{\eta} \|u^{\epsilon_0}\|_{H^p(\Omega)} + \delta\big)
  + \theta^{k/2} \|u^{(0)} - u^\delta_{\min}\|_{H^p(\Omega)}.$$ -/
theorem gradientDescent_noisy_combined_bound (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 < M) :
    ∃ lam₀ > 1, ∀ lam > lam₀, ∃ C > 0, ∀ eta ∈ Set.Ioc (0 : ℝ) 1, ∃ kappa₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ kappa ∈ Set.Ioo (0 : ℝ) kappa₀, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (delta : ℝ), 0 < delta →
        ∀ (fStar gStar fDelta gDelta : EuclideanSpace ℝ (Fin d) → ℝ),
        ∀ (errFunc u_eps0 u_min : HpSpace d R p),
          ‖errFunc‖ ≤ delta →
          (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
            sobolevC2Rep d R hR p hp errFunc x = fDelta x - fStar x) →
          (∀ x ∈ gammaPlus d R,
            partialZWithin d R (sobolevC2Rep d R hR p hp errFunc) x = gDelta x - gStar x) →
          u_eps0 ∈ admissibleSet d R hR p hp fStar gStar ∩
            Metric.ball (0 : HpSpace d R p) (M - delta) →
          (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
            -eps0 * Δ (sobolevC2Rep d R hR p hp u_eps0) x +
              F x (sobolevC2Rep d R hR p hp u_eps0 x)
                (gradient (sobolevC2Rep d R hR p hp u_eps0) x) = 0) →
          u_min ∈ admissibleSet d R hR p hp fDelta gDelta ∩
            Metric.ball (0 : HpSpace d R p) (M / 3) →
          (∀ v ∈ admissibleSet d R hR p hp fDelta gDelta ∩
              Metric.closedBall (0 : HpSpace d R p) M,
            costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
              costFunctional d R hR p hp lam beta r b eps0 eta F v) →
          ∀ u0 ∈ admissibleSet d R hR p hp fDelta gDelta ∩
            Metric.ball (0 : HpSpace d R p) (M / 3),
          ∀ k ≥ 1,
            ‖toH1L d R p (by omega)
                (gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa
                  u0 k - u_eps0)‖ ≤
              C * (Real.sqrt eta * ‖u_eps0‖ + delta) + θ ^ ((k : ℝ) / 2) * ‖u0 - u_min‖ := by
  obtain ⟨lam₁, hlam₁, C_conv, hC_conv, hconv⟩ := convexification_strong_convexity_uniform d R hR p
    hp beta r b eps0 hbeta hr hb heps0 F hF M hM
  obtain ⟨lam₂, hlam₂, hgd⟩ := gradientDescent_converges d R hR p hp beta r b eps0 hbeta hr hb
    heps0 F hF M hM
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun lam hlam ↦ ?_⟩
  obtain ⟨C_sq, hC_sq, hstab⟩ := noisy_minimizer_stability_uniform d R hR p hp lam beta r b eps0
    hbeta hr hb F hF M C_conv hM hC_conv
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.2 hC_sq, fun eta heta ↦ ?_⟩
  obtain ⟨kappa₀, hkappa₀, hgd_k⟩ := hgd lam (lt_of_le_of_lt (le_max_right _ _) hlam) eta heta.1
  refine ⟨kappa₀, hkappa₀, fun kappa hkappa ↦ ?_⟩
  obtain ⟨θ, hθ, hgd_th⟩ := hgd_k kappa hkappa
  refine ⟨θ, hθ, fun delta hdelta fStar gStar fDelta gDelta
      errFunc u_eps0 u_min herr_norm herr_bdry herr_gz hu_eps0_mem hu_eps0_pde hu_min_ball
      hu_min u0 hu0_ball k hk ↦ ?_⟩
  have hu_min_cl : u_min ∈ admissibleSet d R hR p hp fDelta gDelta ∩
      Metric.closedBall (0 : HpSpace d R p) M :=
    ⟨hu_min_ball.1, ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith only [hM]) hu_min_ball.2)⟩
  have hstab_sq := hstab eta heta delta hdelta fStar gStar fDelta gDelta errFunc u_eps0 u_min
    herr_norm herr_bdry herr_gz hu_eps0_mem hu_eps0_pde
    (fun u hu v hv ↦ (hconv lam (lt_of_le_of_lt (le_max_left _ _) hlam) eta heta.1
      fDelta gDelta u hu v hv).1)
    hu_min_cl hu_min
  have hsum_sq : eta * ‖u_eps0‖ ^ 2 + delta ^ 2 ≤ (Real.sqrt eta * ‖u_eps0‖ + delta) ^ 2 := by
    have hsq_eta : (Real.sqrt eta * ‖u_eps0‖) ^ 2 = eta * ‖u_eps0‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt heta.1.le]
    nlinarith only [hsq_eta, mul_nonneg (Real.sqrt_nonneg eta) (norm_nonneg u_eps0), hdelta]
  have hstab_rt : ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ≤
      Real.sqrt C_sq * (Real.sqrt eta * ‖u_eps0‖ + delta) := by
    have h1 : ‖toH1L d R p (by omega) (u_min - u_eps0)‖ ^ 2 ≤
        C_sq * (Real.sqrt eta * ‖u_eps0‖ + delta) ^ 2 :=
      hstab_sq.trans (mul_le_mul_of_nonneg_left hsum_sq hC_sq.le)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_sq.le,
      Real.sqrt_sq (by positivity)] at h2
  have hgd_bd := (hgd_th fDelta gDelta u_min hu_min_ball hu_min u0 hu0_ball).2 k hk
  let uk := gradientDescentSeq d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta kappa u0 k
  have htri : ‖toH1L d R p (by omega) (uk - u_eps0)‖ ≤
      ‖toH1L d R p (by omega) (uk - u_min)‖ + ‖toH1L d R p (by omega) (u_min - u_eps0)‖ := by
    rw [show uk - u_eps0 = (uk - u_min) + (u_min - u_eps0) from by module, map_add]
    exact norm_add_le _ _
  have h1 : ‖toH1L d R p (by omega) (uk - u_min)‖ ≤ ‖uk - u_min‖ :=
    norm_toH1L_le d R p (by omega) (uk - u_min)
  linarith only [htri, h1, hgd_bd, hstab_rt]

end NoiseStability

end Papers.arxiv_2104_05870
