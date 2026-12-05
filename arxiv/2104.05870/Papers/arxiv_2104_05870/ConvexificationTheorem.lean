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

public import «Papers».arxiv_2104_05870.ConvexificationFunctional

import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Convexification Theorem (Theorem 4.1)

Formalization of Theorem 4.1 (`\label{thm convex}`, equations `\eqref{4.2}`, `\eqref{convex}`,
and `\eqref{convex1}`) and its variational optimality consequences from Section 4 (lines 782--948)
of Klibanov, Nguyen, and Tran (`arXiv:2104.05870`).

## Main declarations

* `Papers.«arxiv-2104.05870».sobolev_F_lip_rem`: Lipschitz and Taylor remainder bounds along
  `sobolevC2Rep`.
* `Papers.«arxiv-2104.05870».costFunctional_taylor_bound`: quadratic Taylor remainder bound for
  `costFunctional` on `Metric.closedBall 0 M`.
* `Papers.«arxiv-2104.05870».costFunctional_hasFDerivAt`,
  `Papers.«arxiv-2104.05870».costFunctional_fderiv_on_testSubspace`,
  `Papers.«arxiv-2104.05870».continuous_costFunctional`: Theorem 4.1 Part 1 (`\eqref{4.2}`).
* `Papers.«arxiv-2104.05870».convexification_strong_convexity_uniform`,
  `Papers.«arxiv-2104.05870».convexification_strong_convexity`: Theorem 4.1 Part 2 strong
  convexity (`\eqref{convex}`) and Riesz gradient monotonicity (`\eqref{convex1}`).
* `Papers.«arxiv-2104.05870».existsUnique_minimizer_costFunctional`,
  `Papers.«arxiv-2104.05870».convexification_strong_convexity_and_minimizer`: unique minimizer of
  `costFunctional` on $H \cap \overline{B(M)}$.
* `Papers.«arxiv-2104.05870».minimizer_costFunctionalDeriv_nonneg`,
  `Papers.«arxiv-2104.05870».minimizer_rieszGradient_inner_nonneg`,
  `Papers.«arxiv-2104.05870».rieszGradient_eq_zero_of_isMinOn_ball`: first-order variational
  inequality and interior Euler--Lagrange equation.

## Source correspondence

Section 4 (Theorem 4.1 `\label{thm convex}`, lines 782--948) of
`paper-revision-no_color.tex`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Gradient

namespace Papers.arxiv_2104_05870

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 4.4: Fréchet Differentiability and Quadratic Taylor Bound (Theorem 4.1 Part 1) -/

section DifferentiabilityAndTaylor

private def fTaylorRem (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (F : Vec d → ℝ → Vec d → ℝ)
    (u v : HpSpace d R p) (x : Vec d) : ℝ :=
  F x (sobolevC2Rep d R hR p hp v x) (gradient (sobolevC2Rep d R hR p hp v) x) -
    F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x) -
    deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u) x))
      (sobolevC2Rep d R hR p hp u x) * (sobolevC2Rep d R hR p hp (v - u) x) -
    ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u x) q)
        (gradient (sobolevC2Rep d R hR p hp u) x),
      gradient (sobolevC2Rep d R hR p hp (v - u)) x⟫_ℝ

section TaylorHelpers
variable {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)

private lemma costLinResidual_add_fTaylorRem (eps0 : ℝ) (F : Vec d → ℝ → Vec d → ℝ)
    (u v : HpSpace d R p) (x : Vec d) :
    costLinResidual d R hR p hp eps0 F u (v - u) x + fTaylorRem d R hR p hp F u v x =
      -eps0 * Δ (sobolevC2Rep d R hR p hp (v - u)) x +
        (F x (sobolevC2Rep d R hR p hp v x) (gradient (sobolevC2Rep d R hR p hp v) x) -
         F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)) := by
  rw [costLinResidual_apply]; dsimp only [fTaylorRem]; ring

private lemma costResidual_diff_sq_pt (lam beta r b eps0 : ℝ) {F : Vec d → ℝ → Vec d → ℝ}
    (u v : HpSpace d R p) {x : Vec d} (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    carlemanWeight d lam beta r b x * costResidual d R hR p hp eps0 F v x ^ 2 -
        carlemanWeight d lam beta r b x * costResidual d R hR p hp eps0 F u x ^ 2 -
        2 * (carlemanWeight d lam beta r b x * costResidual d R hR p hp eps0 F u x *
          costLinResidual d R hR p hp eps0 F u (v - u) x) =
      carlemanWeight d lam beta r b x *
        (2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
          (costLinResidual d R hR p hp eps0 F u (v - u) x +
            fTaylorRem d R hR p hp F u v x) ^ 2) := by
  have hres : costResidual d R hR p hp eps0 F v x = costResidual d R hR p hp eps0 F u x +
      (costLinResidual d R hR p hp eps0 F u (v - u) x + fTaylorRem d R hR p hp F u v x) := by
    rw [costLinResidual_add_fTaylorRem, costResidual_apply, costResidual_apply,
      show Δ (sobolevC2Rep d R hR p hp v) x = Δ (sobolevC2Rep d R hR p hp u) x +
          Δ (sobolevC2Rep d R hR p hp (v - u)) x from
        by rw [← laplacian_sobolevC2Rep_add u (v - u) hx, add_sub_cancel]]
    ring
  rw [hres]; ring

private lemma costFunctional_diff_expansion (hR : 0 < R) (lam beta r b eps0 eta : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) {F : Vec d → ℝ → Vec d → ℝ}
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2)
      (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (u v : HpSpace d R p) :
    costFunctional d R hR p hp lam beta r b eps0 eta F v -
        costFunctional d R hR p hp lam beta r b eps0 eta F u -
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) =
      (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        (2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
          (costLinResidual d R hR p hp eps0 F u (v - u) x +
            fTaylorRem d R hR p hp F u v x) ^ 2)) + eta * ‖v - u‖ ^ 2 := by
  have hcf : ∀ z, costFunctional d R hR p hp lam beta r b eps0 eta F z =
      (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F z x ^ 2) + eta * ‖z‖ ^ 2 :=
    fun z ↦ costFunctional_eq_costResidual d R hR p hp lam beta r b eps0 eta F z
  have hcd := costFunctionalDeriv_eq_costResidual d R hR p hp lam beta r b eps0 eta F hF hr hb
    hbeta u (v - u)
  have hnorm : eta * ‖v‖ ^ 2 - eta * ‖u‖ ^ 2 - 2 * eta * ⟪u, v - u⟫_ℝ = eta * ‖v - u‖ ^ 2 := by
    rw [show ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 by
      simpa [add_sub_cancel] using norm_add_sq_real u (v - u)]
    ring
  have hint : (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F v x ^ 2) -
      (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F u x ^ 2) -
      2 * (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        costResidual d R hR p hp eps0 F u x * costLinResidual d R hR p hp eps0 F u (v - u) x) =
      ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
          costResidual d R hR p hp eps0 F v x ^ 2 -
        carlemanWeight d lam beta r b x * costResidual d R hR p hp eps0 F u x ^ 2 -
        2 * (carlemanWeight d lam beta r b x * costResidual d R hR p hp eps0 F u x *
          costLinResidual d R hR p hp eps0 F u (v - u) x) := by
    have hiv := integrableOn_costResidual_sq p hp hR lam beta r b eps0 hbeta hr hb hF v
    have hiu := integrableOn_costResidual_sq p hp hR lam beta r b eps0 hbeta hr hb hF u
    have hid := integrableOn_costDeriv_integrand p hp hR lam beta r b eps0 hbeta hr hb hF
      u (v - u)
    rw [← MeasureTheory.integral_sub hiv hiu, ← MeasureTheory.integral_const_mul 2]
    exact (MeasureTheory.integral_sub (hiv.sub hiu) (hid.const_mul 2)).symm
  rw [hcf v, hcf u, hcd, show ∀ a b c d e f : ℝ, (a + b) - (c + d) - (2 * e + f) =
      (a - c - 2 * e) + (b - d - f) from fun _ _ _ _ _ _ ↦ by ring, hint, hnorm]
  congr 1; exact setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦
    costResidual_diff_sq_pt p hp lam beta r b eps0 u v hx

end TaylorHelpers

/-- Pointwise Lipschitz bounds on $F$, $\partial_s F$, $\nabla_{\mathbf{p}} F$ along
`sobolevC2Rep` on `cubeOpen d R`. -/
theorem sobolev_F_lip_bounds {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) {C_emb M L_F : ℝ}
    (hC_emb : 0 < C_emb) (hL_F : 0 < L_F)
    (hsob : ∀ w : HpSpace d R p, ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      |sobolevC2Rep d R hR p hp w x| ≤ C_emb * ‖w‖ ∧
      ‖gradient (sobolevC2Rep d R hR p hp w) x‖ ≤ C_emb * ‖w‖ ∧
      |Δ (sobolevC2Rep d R hR p hp w) x| ≤ (d : ℝ) * C_emb * ‖w‖)
    (hF_lip : ∀ (x : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin d)),
      x ∈ cubeClosed d R → s₁ ∈ Icc (-(C_emb * M)) (C_emb * M) →
      s₂ ∈ Icc (-(C_emb * M)) (C_emb * M) →
      p₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (C_emb * M) →
      p₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (C_emb * M) →
      |F x s₂ p₂ - F x s₁ p₁| ≤ L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
      |deriv (fun t ↦ F x t p₂) s₂ - deriv (fun t ↦ F x t p₁) s₁| ≤
        L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
      ‖gradient (fun q ↦ F x s₂ q) p₂ - gradient (fun q ↦ F x s₁ q) p₁‖ ≤
        L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
      |F x s₂ p₂ - F x s₁ p₁ - deriv (fun t ↦ F x t p₁) s₁ * (s₂ - s₁) -
          ⟪gradient (fun q ↦ F x s₁ q) p₁, p₂ - p₁⟫_ℝ| ≤
        2 * L_F * ((s₂ - s₁) ^ 2 + ‖p₂ - p₁‖ ^ 2))
    {u v : HpSpace d R p} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :
    |F x (sobolevC2Rep d R hR p hp v x) (gradient (sobolevC2Rep d R hR p hp v) x) -
      F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)| ≤
        L_F * (|sobolevC2Rep d R hR p hp (v - u) x| +
          ‖gradient (sobolevC2Rep d R hR p hp (v - u)) x‖) ∧
    |deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp v) x))
        (sobolevC2Rep d R hR p hp v x) - deriv (fun t ↦ F x t
          (gradient (sobolevC2Rep d R hR p hp u) x)) (sobolevC2Rep d R hR p hp u x)| ≤
        2 * L_F * C_emb * ‖v - u‖ ∧
    ‖gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp v x) q)
        (gradient (sobolevC2Rep d R hR p hp v) x) - gradient (fun q ↦ F x
          (sobolevC2Rep d R hR p hp u x) q) (gradient (sobolevC2Rep d R hR p hp u) x)‖ ≤
        2 * L_F * C_emb * ‖v - u‖ ∧
    |F x (sobolevC2Rep d R hR p hp v x) (gradient (sobolevC2Rep d R hR p hp v) x) -
        F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x) -
        deriv (fun t ↦ F x t (gradient (sobolevC2Rep d R hR p hp u) x))
          (sobolevC2Rep d R hR p hp u x) * (sobolevC2Rep d R hR p hp (v - u) x) -
        ⟪gradient (fun q ↦ F x (sobolevC2Rep d R hR p hp u x) q)
            (gradient (sobolevC2Rep d R hR p hp u) x),
          gradient (sobolevC2Rep d R hR p hp (v - u)) x⟫_ℝ| ≤
      2 * L_F * (sobolevC2Rep d R hR p hp (v - u) x ^ 2 +
        ‖gradient (sobolevC2Rep d R hR p hp (v - u)) x‖ ^ 2) := by
  have hux := hsob u x hx; have hvx := hsob v x hx; have hhx := hsob (v - u) x hx
  have hFl := hF_lip x _ _ _ _ (cubeOpen_subset_cubeClosed d R hx)
    (abs_le.1 (hux.1.trans (mul_le_mul_of_nonneg_left hu hC_emb.le)))
    (abs_le.1 (hvx.1.trans (mul_le_mul_of_nonneg_left hv hC_emb.le)))
    (mem_closedBall_zero_iff.2 (hux.2.1.trans (mul_le_mul_of_nonneg_left hu hC_emb.le)))
    (mem_closedBall_zero_iff.2 (hvx.2.1.trans (mul_le_mul_of_nonneg_left hv hC_emb.le)))
  have hsr : sobolevC2Rep d R hR p hp v x - sobolevC2Rep d R hR p hp u x =
      sobolevC2Rep d R hR p hp (v - u) x := by rw [map_sub, Pi.sub_apply]
  have hsg : gradient (sobolevC2Rep d R hR p hp v) x -
      gradient (sobolevC2Rep d R hR p hp u) x =
      gradient (sobolevC2Rep d R hR p hp (v - u)) x := by
    rw [map_sub]; exact (TauCeti.gradient_sub ((contDiffAt_sobolevC2Rep hp v hx).differentiableAt
      (by norm_num)) ((contDiffAt_sobolevC2Rep hp u hx).differentiableAt (by norm_num))).symm
  have hsum : |sobolevC2Rep d R hR p hp v x - sobolevC2Rep d R hR p hp u x| +
      ‖gradient (sobolevC2Rep d R hR p hp v) x - gradient (sobolevC2Rep d R hR p hp u) x‖ ≤
      2 * C_emb * ‖v - u‖ := by rw [hsr, hsg]; linarith only [hhx.1, hhx.2.1]
  exact ⟨by simpa only [hsr, hsg] using hFl.1,
    (hFl.2.1.trans (mul_le_mul_of_nonneg_left hsum hL_F.le)).trans_eq (by ring),
    (hFl.2.2.1.trans (mul_le_mul_of_nonneg_left hsum hL_F.le)).trans_eq (by ring),
    by simpa only [hsr, hsg, ← sub_sub] using hFl.2.2.2⟩

section DiffAndTaylor

variable (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
  (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
  (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
    F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
  (hr : R + 1 < r) (hb : R + r < b) (hbeta : 1 < beta)

/-- Quadratic Taylor remainder bound for `costFunctional` on `Metric.closedBall 0 M`, with a
constant $C_{\mathrm{quad}}$ independent of $\eta \in [0, 1]$
(specifically `C_int * vol + |eta| + 1`). -/
theorem costFunctional_taylor_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ C_base > 0, ∀ u ∈ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ v ∈ Metric.closedBall (0 : HpSpace d R p) M,
        |costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u)| ≤
          (C_base + |eta|) * ‖v - u‖ ^ 2 := by
  obtain ⟨C_emb, hC_emb, hsob⟩ := exists_sobolev_c2_and_laplacian_bound d R hR p hp
  obtain ⟨B_A, _, _, _, hres⟩ := exists_costResidual_bound p hp hR eps0 hF M hM
  obtain ⟨_, _, _, _, L_F, hL_F, _, hF_lip⟩ := exists_F_bounds_on_cube_box d hR hF (C_emb * M)
  let C_LR := |eps0| * (d : ℝ) * C_emb + 2 * L_F * C_emb
  let C_int := Real.exp (2 * |lam|) * (8 * B_A * L_F * C_emb ^ 2 + C_LR ^ 2)
  refine ⟨C_int * volume.real (cubeOpen d R : Set (Vec d)) + 1, by positivity,
    fun u hu v hv ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hu hv
  rw [costFunctional_diff_expansion p hp hR lam beta r b eps0 eta hbeta hr hb hF u v]
  have hint_bd : |∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
      (2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
        (costLinResidual d R hR p hp eps0 F u (v - u) x + fTaylorRem d R hR p hp F u v x) ^ 2)| ≤
      (C_int * ‖v - u‖ ^ 2) * volume.real (cubeOpen d R : Set (Vec d)) := by
    refine abs_setIntegral_cubeOpen_le fun x hx ↦ ?_
    have hhx := hsob (v - u) x hx
    obtain ⟨hFl, _, _, hRem0⟩ := sobolev_F_lip_bounds p hp F hC_emb hL_F hsob hF_lip hu hv hx
    have hsq_sum : sobolevC2Rep d R hR p hp (v - u) x ^ 2 +
        ‖gradient (sobolevC2Rep d R hR p hp (v - u)) x‖ ^ 2 ≤ 2 * C_emb ^ 2 * ‖v - u‖ ^ 2 := by
      nlinarith only [sq_abs (sobolevC2Rep d R hR p hp (v - u) x),
        pow_le_pow_left₀ (abs_nonneg _) hhx.1 2, pow_le_pow_left₀ (norm_nonneg _) hhx.2.1 2]
    have hRem : |fTaylorRem d R hR p hp F u v x| ≤ 4 * L_F * C_emb ^ 2 * ‖v - u‖ ^ 2 :=
      (by simpa only [fTaylorRem] using hRem0 : |fTaylorRem d R hR p hp F u v x| ≤ _).trans
        ((mul_le_mul_of_nonneg_left hsq_sum (by positivity)).trans_eq (by ring))
    have hLR : |costLinResidual d R hR p hp eps0 F u (v - u) x + fTaylorRem d R hR p hp F u v x| ≤
        C_LR * ‖v - u‖ := by
      rw [costLinResidual_add_fTaylorRem p hp eps0 F u v x]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg]
      exact (add_le_add (mul_le_mul_of_nonneg_left hhx.2.2 (abs_nonneg _)) (hFl.trans
        (mul_le_mul_of_nonneg_left (add_le_add hhx.1 hhx.2.1) hL_F.le))).trans_eq
        (by simp only [C_LR]; ring)
    have hinner : |2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
        (costLinResidual d R hR p hp eps0 F u (v - u) x + fTaylorRem d R hR p hp F u v x) ^ 2| ≤
        (8 * B_A * L_F * C_emb ^ 2 + C_LR ^ 2) * ‖v - u‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ((hres u hu).1 x hx) two_pos.le)
        hRem (abs_nonneg _) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hLR 2)).trans_eq
        (by ring)
    rw [abs_mul, abs_of_nonneg (carlemanWeight_pos d lam beta r b x).le]
    exact (mul_le_mul (carlemanWeight_bounds d lam beta r b hR (zero_lt_one.trans hbeta) hr hb
      (cubeOpen_subset_cubeClosed d R hx)).2 hinner (abs_nonneg _) (Real.exp_pos _).le).trans_eq
      (by simp only [C_int]; ring)
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖)]
  exact (add_le_add hint_bd le_rfl).trans
    ((le_add_of_nonneg_right (sq_nonneg ‖v - u‖)).trans_eq (by ring))

/-- **Theorem 4.1 Part 1 (`\eqref{4.2}`)**: `costFunctionalDeriv ... u` is the Fréchet derivative
of `costFunctional` at every `u : HpSpace d R p`. -/
theorem costFunctional_hasFDerivAt (u : HpSpace d R p) :
    HasFDerivAt (costFunctional d R hR p hp lam beta r b eps0 eta F)
      (costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u) u := by
  obtain ⟨C_base, hC_base, hquad⟩ := costFunctional_taylor_bound d R hR p hp lam beta r b eps0 eta
    F hF hr hb hbeta (‖u‖ + 1) (by positivity)
  let C_quad := C_base + |eta|
  have hC_quad : 0 < C_quad := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  refine Metric.eventually_nhds_iff.2 ⟨min 1 (c / (2 * C_quad)), lt_min one_pos (by positivity),
    fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh; have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
  have hq := hquad u (mem_closedBall_zero_iff.2 (by linarith only [norm_nonneg u])) (u + h)
    (mem_closedBall_zero_iff.2 ((norm_add_le u h).trans (by linarith only [hh1])))
  rw [add_sub_cancel_left] at hq; rw [Real.norm_eq_abs]
  have h1 : C_quad * ‖h‖ ≤ c / 2 := (mul_le_mul_of_nonneg_left (hh.le.trans (min_le_right _ _))
    hC_quad.le).trans_eq (by field_simp [hC_quad.ne'])
  exact (hq.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc]) (norm_nonneg _)))

/-- **Theorem 4.1 Part 1 (`\eqref{4.2}`)**: Explicit Fréchet derivative limit along the test
subspace $H_0$. -/
theorem costFunctional_fderiv_on_testSubspace (u : HpSpace d R p) :
    Tendsto (fun h : HpSpace d R p ↦
        |costFunctional d R hR p hp lam beta r b eps0 eta F (u + h) -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u h| / ‖h‖)
      (𝓝[(testSubspace d R hR p hp : Set (HpSpace d R p))] 0) (𝓝 0) := by
  have hfd := costFunctional_hasFDerivAt d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [(hfd (half_pos hε)).filter_mono nhdsWithin_le_nhds] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  by_cases h0 : ‖h‖ = 0
  · simp [h0, hε]
  · exact ((div_le_div_of_nonneg_right (Real.norm_eq_abs _ ▸ hh) (norm_nonneg _)).trans_eq
      (mul_div_cancel_right₀ _ h0)).trans_lt (half_lt_self hε)

end DiffAndTaylor

/-- Continuity of `costFunctional` on `HpSpace d R p`. -/
theorem continuous_costFunctional (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (hr : R + 1 < r) (hb : R + r < b) (hbeta : 1 < beta) :
    Continuous (costFunctional d R hR p hp lam beta r b eps0 eta F) :=
  continuous_iff_continuousAt.2 fun u ↦
    (costFunctional_hasFDerivAt d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u).continuousAt

end DifferentiabilityAndTaylor

/-! ### Section 4.5: Theorem 4.1 Part 2 — Strong Convexity, Unique Minimizer, and Optimality -/

section ConvexificationAndMinimizer

section StrongConvexityHelpers
variable {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)

private lemma integrableOn_weighted_sobolev (hR : 0 < R) (lam beta r b : ℝ) (hbeta : 1 < beta)
    (hr : R + 1 < r) (hb : R + r < b) (h : HpSpace d R p) :
    IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x *
        (Δ (sobolevC2Rep d R hR p hp h) x) ^ 2) (cubeOpen d R : Set (Vec d)) volume ∧
    IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x *
        (sobolevC2Rep d R hR p hp h x) ^ 2) (cubeOpen d R : Set (Vec d)) volume ∧
    IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x *
        ‖gradient (sobolevC2Rep d R hR p hp h) x‖ ^ 2) (cubeOpen d R : Set (Vec d)) volume ∧
    IntegrableOn (fun x ↦ (sobolevC2Rep d R hR p hp h x) ^ 2) (cubeOpen d R : Set (Vec d))
      volume ∧
    IntegrableOn (fun x ↦ ‖gradient (sobolevC2Rep d R hR p hp h) x‖ ^ 2)
      (cubeOpen d R : Set (Vec d)) volume := by
  obtain ⟨C_emb, _, hsob⟩ := exists_sobolev_c2_and_laplacian_bound d R hR p hp
  have hw := (continuousOn_carlemanWeight d lam beta r b hr hb hR).mono
    (cubeOpen_subset_cubeClosed d R)
  have hmk : ∀ g : Vec d → ℝ, ContinuousOn g (cubeOpen d R : Set (Vec d)) → ∀ B : ℝ,
      (∀ x ∈ (cubeOpen d R : Set (Vec d)), 0 ≤ g x ∧ g x ≤ B) →
      IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x * g x)
        (cubeOpen d R : Set (Vec d)) volume ∧
      IntegrableOn g (cubeOpen d R : Set (Vec d)) volume := fun g hg B hB ↦
    ⟨integrableOn_cubeOpen_of_continuousOn_bounded (hw.mul hg) (Real.exp (2 * |lam|) * B)
      fun x hx ↦ by
        rw [abs_mul, abs_of_nonneg (carlemanWeight_pos d lam beta r b x).le,
          abs_of_nonneg (hB x hx).1]
        exact mul_le_mul (carlemanWeight_bounds d lam beta r b hR (zero_lt_one.trans hbeta) hr hb
          (cubeOpen_subset_cubeClosed d R hx)).2 (hB x hx).2 (hB x hx).1 (Real.exp_pos _).le,
     integrableOn_cubeOpen_of_continuousOn_bounded hg B fun x hx ↦
       (abs_of_nonneg (hB x hx).1).symm ▸ (hB x hx).2⟩
  have h2 := hmk _ (((contDiffOn_sobolevC2Rep d R hR p hp h).continuousOn.mono
    (cubeOpen_subset_cubeClosed d R)).pow 2) ((C_emb * ‖h‖) ^ 2) fun x hx ↦ ⟨sq_nonneg _,
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hsob h x hx).1 2)⟩
  have h3 := hmk _ ((continuousOn_gradient_sobolevC2Rep hR h).norm.pow 2) ((C_emb * ‖h‖) ^ 2)
    fun x hx ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hsob h x hx).2.1 2⟩
  exact ⟨(hmk _ ((continuousOn_laplacian_sobolevC2Rep hR h).pow 2) (((d : ℝ) * C_emb * ‖h‖) ^ 2)
    fun x hx ↦ ⟨sq_nonneg _, (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (hsob h x hx).2.2 2)⟩).1, h2.1, h3.1, h2.2, h3.2⟩

private lemma pointwise_convexification_lower_bound (lam beta r b eps0 : ℝ)
    (F : Vec d → ℝ → Vec d → ℝ) {C_emb M B_A L_F : ℝ} (hC_emb : 0 < C_emb) (hL_F : 0 < L_F)
    (hsob : ∀ w : HpSpace d R p, ∀ x ∈ (cubeOpen d R : Set (Vec d)),
      |sobolevC2Rep d R hR p hp w x| ≤ C_emb * ‖w‖ ∧
      ‖gradient (sobolevC2Rep d R hR p hp w) x‖ ≤ C_emb * ‖w‖ ∧
      |Δ (sobolevC2Rep d R hR p hp w) x| ≤ (d : ℝ) * C_emb * ‖w‖)
    (hF_lip : ∀ (x : Vec d) (s₁ s₂ : ℝ) (p₁ p₂ : Vec d),
      x ∈ cubeClosed d R → s₁ ∈ Icc (-(C_emb * M)) (C_emb * M) →
      s₂ ∈ Icc (-(C_emb * M)) (C_emb * M) →
      p₁ ∈ closedBall (0 : Vec d) (C_emb * M) → p₂ ∈ closedBall (0 : Vec d) (C_emb * M) →
      |F x s₂ p₂ - F x s₁ p₁| ≤ L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
      |deriv (fun t ↦ F x t p₂) s₂ - deriv (fun t ↦ F x t p₁) s₁| ≤
        L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
      ‖gradient (fun q ↦ F x s₂ q) p₂ - gradient (fun q ↦ F x s₁ q) p₁‖ ≤
        L_F * (|s₂ - s₁| + ‖p₂ - p₁‖) ∧
      |F x s₂ p₂ - F x s₁ p₁ - deriv (fun t ↦ F x t p₁) s₁ * (s₂ - s₁) -
          ⟪gradient (fun q ↦ F x s₁ q) p₁, p₂ - p₁⟫_ℝ| ≤
        2 * L_F * ((s₂ - s₁) ^ 2 + ‖p₂ - p₁‖ ^ 2))
    (u v : HpSpace d R p) (hu_ball : ‖u‖ ≤ M) (hv_ball : ‖v‖ ≤ M) {x : Vec d}
    (hx : x ∈ (cubeOpen d R : Set (Vec d)))
    (hA_bd : |costResidual d R hR p hp eps0 F u x| ≤ B_A) :
    (1 / 2) * eps0 ^ 2 * (carlemanWeight d lam beta r b x *
        (Δ (sobolevC2Rep d R hR p hp (v - u)) x) ^ 2) -
      (4 * B_A * L_F + 2 * L_F ^ 2) *
        (carlemanWeight d lam beta r b x * (sobolevC2Rep d R hR p hp (v - u) x) ^ 2) -
      (4 * B_A * L_F + 2 * L_F ^ 2) * (carlemanWeight d lam beta r b x *
          ‖gradient (sobolevC2Rep d R hR p hp (v - u)) x‖ ^ 2) ≤
    carlemanWeight d lam beta r b x *
      (2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
        (costLinResidual d R hR p hp eps0 F u (v - u) x +
          fTaylorRem d R hR p hp F u v x) ^ 2) := by
  obtain ⟨hFl, _, _, hrem0⟩ :=
    sobolev_F_lip_bounds p hp F hC_emb hL_F hsob hF_lip hu_ball hv_ball hx
  have hrem : |fTaylorRem d R hR p hp F u v x| ≤
      2 * L_F * (sobolevC2Rep d R hR p hp (v - u) x ^ 2 +
        ‖gradient (sobolevC2Rep d R hR p hp (v - u)) x‖ ^ 2) := by
    simpa only [fTaylorRem] using hrem0
  let rv := sobolevC2Rep d R hR p hp (v - u) x
  let gv := gradient (sobolevC2Rep d R hR p hp (v - u)) x
  let ΔF := F x (sobolevC2Rep d R hR p hp v x) (gradient (sobolevC2Rep d R hR p hp v) x) -
    F x (sobolevC2Rep d R hR p hp u x) (gradient (sobolevC2Rep d R hR p hp u) x)
  have hrv : (|rv| + ‖gv‖) ^ 2 ≤ 2 * (rv ^ 2 + ‖gv‖ ^ 2) := by
    nlinarith only [sq_nonneg (|rv| - ‖gv‖), sq_abs rv]
  have hΔF : ΔF ^ 2 ≤ 2 * L_F ^ 2 * (rv ^ 2 + ‖gv‖ ^ 2) := by
    have h1 := (sq_abs ΔF).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hFl 2); rw [mul_pow] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hrv (sq_nonneg _)).trans_eq (by ring))
  have hsq : (1 / 2) * eps0 ^ 2 * (Δ (sobolevC2Rep d R hR p hp (v - u)) x) ^ 2 - ΔF ^ 2 ≤
      (costLinResidual d R hR p hp eps0 F u (v - u) x + fTaylorRem d R hR p hp F u v x) ^ 2 := by
    rw [costLinResidual_add_fTaylorRem p hp eps0 F u v x]
    nlinarith only [sq_nonneg (-eps0 * Δ (sobolevC2Rep d R hR p hp (v - u)) x + 2 * ΔF)]
  have hcr : -(4 * B_A * L_F * (rv ^ 2 + ‖gv‖ ^ 2)) ≤
      2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x := by
    refine neg_le_of_abs_le ?_; rw [abs_mul, abs_mul, abs_two]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hA_bd two_pos.le) hrem (abs_nonneg _)
      (mul_nonneg two_pos.le ((abs_nonneg _).trans hA_bd))).trans_eq (by ring)
  exact (show _ = carlemanWeight d lam beta r b x * ((1 / 2) * eps0 ^ 2 *
      (Δ (sobolevC2Rep d R hR p hp (v - u)) x) ^ 2 - (4 * B_A * L_F + 2 * L_F ^ 2) *
        (rv ^ 2 + ‖gv‖ ^ 2)) from by dsimp only [rv, gv]; ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [hcr, hsq, hΔF])
      (carlemanWeight_pos d lam beta r b x).le)

end StrongConvexityHelpers

/-- Uniform strong convexity (`\eqref{convex}`, `\eqref{convex1}`, and Riesz gradient
monotonicity) with $\lambda_0$ and $C$ independent of the boundary data $(f, g)$. -/
theorem convexification_strong_convexity_uniform (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 < M) :
    ∃ lam₀ > 1, ∃ C > 0, ∀ lam > lam₀, ∀ eta > 0,
      ∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ u ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
        (costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
        (costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v (v - u) -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
        (⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v : HpSpace d R p) -
            (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u : HpSpace d R p),
            v - u⟫_ℝ ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) := by
  obtain ⟨C_c, hC_c, hcarl_beta⟩ := carleman_estimate d hR hr hb
  obtain ⟨lam_c, _, hcarl⟩ := hcarl_beta hbeta
  obtain ⟨C_emb, hC_emb, hsob⟩ := exists_sobolev_c2_and_laplacian_bound d R hR p hp
  obtain ⟨B_A, _, _, _, hres⟩ := exists_costResidual_bound p hp hR eps0 hF M hM.le
  obtain ⟨_, _, _, _, L_F, hL_F, _, hF_lip⟩ := exists_F_bounds_on_cube_box d hR hF (C_emb * M)
  have hb0 : 0 < b := by linarith only [hR, hr, hb]
  have hr0 : 0 < -R + r := by linarith only [hr]
  let A_u := C_c * beta ^ 2 * (beta - 1) * b ^ (-3 * beta) * (-R + r) ^ (2 * beta)
  let A_g := C_c * (beta - 1) * b ^ (-beta)
  have hA_u : 0 < A_u := by dsimp only [A_u]; positivity
  have hA_g : 0 < A_g := by dsimp only [A_g]; positivity
  let K_err := 4 * B_A * L_F + 2 * L_F ^ 2
  let lam₀ := max (max 2 lam_c)
    (max (2 * (K_err + 1) / (eps0 ^ 2 * A_u)) (2 * (K_err + 1) / (eps0 ^ 2 * A_g)))
  refine ⟨lam₀, lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)),
    1, one_pos, fun lam hlam eta heta f g ↦ ?_⟩
  have hlam1 : 1 < lam :=
    lt_of_lt_of_le (by norm_num) ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hlam.le)
  have hcu : 1 ≤ (1 / 2) * eps0 ^ 2 * A_u * lam ^ 3 - K_err := by
    have hlu := (div_lt_iff₀ (mul_pos (sq_pos_of_pos heps0) hA_u)).1
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlam)
    have hlam3 : lam ≤ lam ^ 3 := by nlinarith only [hlam1, sq_nonneg (lam - 1)]
    linarith only [hlu, mul_le_mul_of_nonneg_left hlam3 (mul_pos (sq_pos_of_pos heps0) hA_u).le]
  have hcg : 1 ≤ (1 / 2) * eps0 ^ 2 * A_g * lam - K_err := by
    linarith only [(div_lt_iff₀ (mul_pos (sq_pos_of_pos heps0) hA_g)).1
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlam)]
  let K := admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M
  have hpart1 : ∀ u ∈ K, ∀ v ∈ K,
      costFunctional d R hR p hp lam beta r b eps0 eta F v -
          costFunctional d R hR p hp lam beta r b eps0 eta F u -
          costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
        1 * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2 := by
    intro u ⟨hu_adm, hu_ball⟩ v ⟨hv_adm, hv_ball⟩; rw [mem_closedBall_zero_iff] at hu_ball hv_ball
    let h := v - u; let w := carlemanWeight d lam beta r b; let hrp := sobolevC2Rep d R hR p hp h
    have hh_adm := mem_testSubspace_iff.1 (sub_mem_testSubspace hv_adm hu_adm)
    have hcarl_h := hcarl lam (lt_of_le_of_lt (le_trans (le_max_right _ _)
      (le_max_left _ _)) hlam) hrp (contDiffOn_sobolevC2Rep d R hR p hp h) hh_adm.1 hh_adm.2
    obtain ⟨hiwl, hiwu, hiwg, hiu, hig⟩ :=
      integrableOn_weighted_sobolev p hp hR lam beta r b hbeta hr hb h
    have hint_lb := setIntegral_sub3_le hiwl hiwu hiwg
      ((((integrableOn_costResidual_sq p hp hR lam beta r b eps0 hbeta hr hb hF v).sub
        (integrableOn_costResidual_sq p hp hR lam beta r b eps0 hbeta hr hb hF u)).sub
        ((integrableOn_costDeriv_integrand p hp hR lam beta r b eps0 hbeta hr hb hF u h).const_mul
          2)).congr_fun (fun x hx ↦ costResidual_diff_sq_pt p hp lam beta r b eps0 u v hx)
        (cubeOpen d R).isOpen.measurableSet) fun x hx ↦
      pointwise_convexification_lower_bound p hp lam beta r b eps0 F hC_emb hL_F hsob hF_lip u v
        hu_ball hv_ball hx ((hres u hu_ball).1 x hx)
    have hIw : ∀ g : Vec d → ℝ, IntegrableOn g (cubeOpen d R : Set (Vec d)) volume →
        IntegrableOn (fun x ↦ w x * g x) (cubeOpen d R : Set (Vec d)) volume → (∀ x, 0 ≤ g x) →
        0 ≤ (∫ x in cubeOpen d R, w x * g x) ∧
          (∫ x in cubeOpen d R, g x) ≤ ∫ x in cubeOpen d R, w x * g x := fun g hg hwg hg0 ↦
      ⟨setIntegral_nonneg (cubeOpen d R).isOpen.measurableSet fun x _ ↦
          mul_nonneg (carlemanWeight_pos d lam beta r b x).le (hg0 x),
       setIntegral_mono_on hg hwg (cubeOpen d R).isOpen.measurableSet fun x hx ↦
          le_mul_of_one_le_left (hg0 x) (one_le_carlemanWeight_of_nonneg d lam beta r b hR hr hb
            (by linarith only [hlam1]) (cubeOpen_subset_cubeClosed d R hx))⟩
    obtain ⟨hIu0, hIu_ge⟩ := hIw (fun x ↦ (hrp x) ^ 2) hiu hiwu (fun _ ↦ sq_nonneg _)
    obtain ⟨hIg0, hIg_ge⟩ := hIw (fun x ↦ ‖gradient hrp x‖ ^ 2) hig hiwg (fun _ ↦ sq_nonneg _)
    have hcw : (1 / 2) * eps0 ^ 2 * (A_u * lam ^ 3 * (∫ x in cubeOpen d R, w x * (hrp x) ^ 2) +
          A_g * lam * (∫ x in cubeOpen d R, w x * ‖gradient hrp x‖ ^ 2)) ≤
        (1 / 2) * eps0 ^ 2 * (∫ x in cubeOpen d R, w x * (Δ hrp x) ^ 2) :=
      mul_le_mul_of_nonneg_left (by convert hcarl_h using 1; dsimp only [A_u, A_g, w]; ring)
        (by positivity)
    have hcomb : 1 * ‖toH1L d R p (by omega) h‖ ^ 2 ≤ ∫ x in cubeOpen d R, w x *
        (2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
          (costLinResidual d R hR p hp eps0 F u h x + fTaylorRem d R hR p hp F u v x) ^ 2) := by
      rw [one_mul, norm_toH1L_sq_eq d R hR p hp h, MeasureTheory.integral_add hiu hig]
      change _ ≤ ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x *
        (2 * costResidual d R hR p hp eps0 F u x * fTaylorRem d R hR p hp F u v x +
          (costLinResidual d R hR p hp eps0 F u h x + fTaylorRem d R hR p hp F u v x) ^ 2)
      linarith only [hIu_ge, hIg_ge, le_mul_of_one_le_left hIu0 hcu,
        le_mul_of_one_le_left hIg0 hcg, hcw, hint_lb]
    rw [costFunctional_diff_expansion p hp hR lam beta r b eps0 eta hbeta hr hb hF u v]
    exact add_le_add hcomb le_rfl
  intro u hu v hv; have h1 := hpart1 u hu v hv; have h2 := hpart1 v hv u hu
  rw [show ‖toH1L d R p (by omega) (u - v)‖ ^ 2 = ‖toH1L d R p (by omega) (v - u)‖ ^ 2 from by
      rw [← neg_sub v u, map_neg, norm_neg], norm_sub_rev u v,
    show costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v (u - v) =
      -(costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v (v - u)) from by
        rw [← neg_sub v u, map_neg]] at h2
  have hpart2 : costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v (v - u) -
      costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
      1 * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2 := by
    linarith only [h1, h2,
      (by positivity : 0 ≤ 1 * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2)]
  refine ⟨h1, hpart2, ?_⟩
  let h₀ : testSubspace d R hR p hp := ⟨v - u, sub_mem_testSubspace hv.1 hu.1⟩
  change ⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v : HpSpace d R p) -
    (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u : HpSpace d R p),
    (h₀ : HpSpace d R p)⟫_ℝ ≥ _
  rw [inner_sub_left, inner_rieszGradient, inner_rieszGradient]; exact hpart2

/-- **Theorem 4.1 Part 2 (`\eqref{convex}`, `\eqref{convex1}`)**: Strong convexity of the
convexification functional $J_{\lambda,\beta,\eta}$ and monotonicity of `costFunctionalDeriv` and
`rieszGradient` on $H \cap \overline{B(M)}$. -/
theorem convexification_strong_convexity (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (hM : 0 < M) :
    ∃ lam₀ > 1, ∃ C > 0, ∀ lam > lam₀, ∀ eta > 0,
      ∀ u ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
        (costFunctional d R hR p hp lam beta r b eps0 eta F v -
            costFunctional d R hR p hp lam beta r b eps0 eta F u -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
        (costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v (v - u) -
            costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
        (⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v : HpSpace d R p) -
            (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u : HpSpace d R p),
            v - u⟫_ℝ ≥
          C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) := by
  obtain ⟨lam₀, hlam₀, C, hC, hconv⟩ := convexification_strong_convexity_uniform d R hR p hp
    beta r b eps0 hbeta hr hb heps0 F hF M hM
  exact ⟨lam₀, hlam₀, C, hC, fun lam hlam eta heta ↦ hconv lam hlam eta heta f g⟩

private lemma existsUnique_minimizer_of_strong_convexity {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ) (hbeta : 1 < beta)
    (hr : R + 1 < r) (hb : R + r < b) (heta : 0 < eta) (F : Vec d → ℝ → Vec d → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : Vec d × ℝ × Vec d ↦ F q.1 q.2.1 q.2.2)
      (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (f g : Vec d → ℝ) (M : ℝ)
    (hH : (admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M).Nonempty)
    (hconv : ∀ u ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
      ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
        costFunctional d R hR p hp lam beta r b eps0 eta F v - costFunctional d R hR p hp lam beta
            r b eps0 eta F u - costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb
            hbeta u (v - u) ≥ eta * ‖v - u‖ ^ 2) :
    ∃! u_min : HpSpace d R p,
      u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M ∧
      ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
        costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
          costFunctional d R hR p hp lam beta r b eps0 eta F v := by
  let J := costFunctional d R hR p hp lam beta r b eps0 eta F
  let K := admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M
  have hKcv : Convex ℝ K := (convex_admissibleSet d R hR p hp f g).inter (convex_closedBall 0 M)
  have hmid : ∀ u ∈ K, ∀ v ∈ K,
      (eta / 2) * ‖u - v‖ ^ 2 ≤ J u + J v - 2 * J ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
    intro u hu v hv; let w := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hw : w ∈ K := hKcv hu hv (by norm_num) (by norm_num) (by norm_num)
    have h1 := hconv w hw u hu; have h2 := hconv w hw v hv
    have hDJ : costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta w (u - w) +
        costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta w (v - w) = 0 := by
      rw [← map_add, show (u - w) + (v - w) = 0 by dsimp only [w]; module, map_zero]
    rw [show u - w = (1 / 2 : ℝ) • (u - v) by dsimp only [w]; module] at h1 hDJ
    rw [show v - w = (-(1 / 2 : ℝ)) • (u - v) by dsimp only [w]; module] at h2 hDJ
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)] at h2
    dsimp only [w] at h1 h2 hDJ; dsimp only [J]; linarith only [h1, h2, hDJ]
  let m := sInf (J '' K)
  have hm_le : ∀ u ∈ K, m ≤ J u := fun u hu ↦ csInf_le ⟨0, fun _ ⟨v, _, hy⟩ ↦
    hy ▸ costFunctional_nonneg d R hR p hp lam beta r b eps0 eta heta.le F v⟩ ⟨u, hu, rfl⟩
  have hseq : ∀ n : ℕ, ∃ u ∈ K, J u < m + 1 / ((n : ℝ) + 1) := fun n ↦
    let ⟨_, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hH.image J)
      (lt_add_of_pos_right m (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    ⟨u, hu, hy⟩
  choose u hu_mem hu_lt using hseq
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (4 / (eta * ε ^ 2))
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hw : (1 / 2 : ℝ) • u m₁ + (1 / 2 : ℝ) • u m₂ ∈ K :=
      hKcv (hu_mem m₁) (hu_mem m₂) (by norm_num) (by norm_num) (by norm_num)
    have hle : ∀ k ≥ N, 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun k hk ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hdiff : J (u m₁) + J (u m₂) - 2 * J ((1 / 2 : ℝ) • u m₁ + (1 / 2 : ℝ) • u m₂) <
        2 / ((N : ℝ) + 1) := by
      linarith only [hu_lt m₁, hu_lt m₂, hm_le _ hw, hle m₁ hm₁, hle m₂ hm₂,
        (by ring : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1))]
    have hlt := (div_lt_iff₀ (by positivity)).1 (hN.trans (lt_add_one _))
    have hbound : 2 / ((N : ℝ) + 1) < (eta / 2) * ε ^ 2 :=
      (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hlt])
    rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (lt_of_mul_lt_mul_left
      ((hmid _ (hu_mem m₁) _ (hu_mem m₂)).trans_lt (hdiff.trans hbound)) (by positivity))
  obtain ⟨u_min, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hu_min_mem : u_min ∈ K :=
    ((isClosed_admissibleSet d R hR p hp f g).inter Metric.isClosed_closedBall).mem_of_tendsto
      hu_lim (Eventually.of_forall hu_mem)
  have hu_min_le : ∀ v ∈ K, J u_min ≤ J v := fun v hv ↦ by
    have htend : Tendsto (fun n : ℕ ↦ J v + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (J v)) := by
      simpa using (tendsto_const_nhds (x := J v)).add tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp only [J] at htend ⊢
    exact le_of_tendsto_of_tendsto (((continuous_costFunctional d R hR p hp lam beta r b eps0
      eta F hF hr hb hbeta).continuousAt.tendsto).comp hu_lim) htend (Eventually.of_forall fun n ↦
        by change J (u n) ≤ J v + (1 : ℝ) / ((n : ℝ) + 1); linarith only [hu_lt n, hm_le v hv])
  refine ⟨u_min, ⟨hu_min_mem, hu_min_le⟩, fun v ⟨hv_mem, hv_min⟩ ↦ ?_⟩
  have hw : (1 / 2 : ℝ) • u_min + (1 / 2 : ℝ) • v ∈ K :=
    hKcv hu_min_mem hv_mem (by norm_num) (by norm_num) (by norm_num)
  have hle0 : (eta / 2) * ‖u_min - v‖ ^ 2 ≤ 0 := by
    have h0 := hmid u_min hu_min_mem v hv_mem; have h1 := hu_min_le _ hw; have h2 := hv_min _ hw
    dsimp only [J] at h0 h1; linarith only [h0, h1, h2]
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    (nonpos_of_mul_nonpos_right hle0 (by positivity)) (sq_nonneg _))))).symm

/-- **Theorem 4.1 Part 2 (Unique Minimizer)**: For $\lambda > \lambda_0$ and $\eta > 0$,
`costFunctional` attains a unique minimizer on $H \cap \overline{B(M)}$. -/
theorem existsUnique_minimizer_costFunctional (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (hM : 0 < M)
    (hH : (admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M).Nonempty) :
    ∃ lam₀ > 1, ∀ lam > lam₀, ∀ eta > 0,
      ∃! u_min : HpSpace d R p,
        u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M ∧
        ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
          costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
            costFunctional d R hR p hp lam beta r b eps0 eta F v := by
  obtain ⟨lam₀, hlam₀, C, _, hconv⟩ := convexification_strong_convexity d R hR p hp beta r b eps0
    hbeta hr hb heps0 F hF f g M hM
  refine ⟨lam₀, hlam₀, fun lam hlam eta heta ↦ existsUnique_minimizer_of_strong_convexity hR hp
    lam beta r b eps0 eta hbeta hr hb heta F hF f g M hH fun u hu v hv ↦ ?_⟩
  linarith only [(hconv lam hlam eta heta u hu v hv).1,
    (by positivity : 0 ≤ C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2)]

/-- Combined Theorem 4.1 Part 2 giving uniform strong convexity (`\eqref{convex}`,
`\eqref{convex1}`, Riesz gradient monotonicity) and unique minimizer existence for any admissible
data $(f, g)$ with $H \cap \overline{B(M)} \neq \emptyset$ under one $\lambda_0, C$. -/
theorem convexification_strong_convexity_and_minimizer (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R)
    (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (beta r b eps0 : ℝ)
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (heps0 : 0 < eps0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
    (M : ℝ) (hM : 0 < M) :
    ∃ lam₀ > 1, ∃ C > 0, ∀ lam > lam₀, ∀ eta > 0,
      ∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ u ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
         ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
          (costFunctional d R hR p hp lam beta r b eps0 eta F v -
              costFunctional d R hR p hp lam beta r b eps0 eta F u -
              costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
            C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
          (costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v (v - u) -
              costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u (v - u) ≥
            C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2) ∧
          (⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta v : HpSpace d R p) -
              (rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u :
                HpSpace d R p), v - u⟫_ℝ ≥
            C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2 + eta * ‖v - u‖ ^ 2)) ∧
        ((admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M).Nonempty →
          ∃! u_min : HpSpace d R p,
            u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M ∧
            ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
              costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
                costFunctional d R hR p hp lam beta r b eps0 eta F v) := by
  obtain ⟨lam₀, hlam₀, C, hC, hconv⟩ := convexification_strong_convexity_uniform d R hR p hp
    beta r b eps0 hbeta hr hb heps0 F hF M hM
  refine ⟨lam₀, hlam₀, C, hC, fun lam hlam eta heta f g ↦
    ⟨hconv lam hlam eta heta f g, fun hH ↦ existsUnique_minimizer_of_strong_convexity hR hp lam
      beta r b eps0 eta hbeta hr hb heta F hF f g M hH fun u hu v hv ↦ ?_⟩⟩
  linarith only [(hconv lam hlam eta heta f g u hu v hv).1,
    (by positivity : 0 ≤ C * ‖toH1L d R p (by omega) (v - u)‖ ^ 2)]

section VariationalOptimality

variable (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
  (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (lam beta r b eps0 eta : ℝ)
  (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
  (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (hF : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
    F q.1 q.2.1 q.2.2) (cubeClosed d R ×ˢ Set.univ ×ˢ Set.univ))
  (f g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (u_min : HpSpace d R p)

/-- First-order variational inequality on $H \cap \overline{B(M)}$: any minimizer $u_{\min}$ of
`costFunctional` on $H \cap \overline{B(M)}$ satisfies
$DJ_{\lambda,\beta,\eta}(u_{\min})(v - u_{\min}) \ge 0$ for all $v \in H \cap \overline{B(M)}$. -/
theorem minimizer_costFunctionalDeriv_nonneg
    (hu_mem : u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M)
    (hu_min : ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
      costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
        costFunctional d R hR p hp lam beta r b eps0 eta F v)
    {v : HpSpace d R p}
    (hv : v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M) :
    0 ≤ costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min
      (v - u_min) := by
  by_contra! hneg
  let DJ := costFunctionalDeriv d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta
  have hfd := costFunctional_hasFDerivAt d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
  let ε := -(DJ u_min (v - u_min)) / (2 * (‖v - u_min‖ + 1))
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.1
    (hfd (div_pos (neg_pos.2 hneg) (by positivity) : 0 < ε))
  let t := min (1 / 2) (δ / (2 * (‖v - u_min‖ + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hnt : ‖t • (v - u_min)‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le,
      show ‖v - u_min‖ = ‖v - u_min‖ from rfl]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hδ, norm_nonneg (v - u_min)]
  have hmem : u_min + t • (v - u_min) ∈
      admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M := by
    rw [show u_min + t • (v - u_min) = (1 - t) • u_min + t • v by module]
    exact ((convex_admissibleSet d R hR p hp f g).inter (convex_closedBall 0 M)) hu_mem hv
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) ht.le (by ring)
  have hbd := (abs_le.1 (Real.norm_eq_abs _ ▸ hδ_bd (y := t • (v - u_min))
    ((dist_zero_right (t • (v - u_min))).symm ▸ hnt))).2
  rw [map_smul, smul_eq_mul] at hbd
  have hm : ε * ‖v - u_min‖ < -(DJ u_min (v - u_min)) / 2 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith only [neg_pos.2 hneg, norm_nonneg (v - u_min)]
  have heps : ε * ‖t • (v - u_min)‖ ≤ -(t * DJ u_min (v - u_min)) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]; nlinarith only [ht, hm]
  linarith only [sub_nonneg.2 (hu_min _ hmem), hbd, heps, mul_neg_of_pos_of_neg ht hneg]

/-- First-order variational inequality in terms of `rieszGradient`. -/
theorem minimizer_rieszGradient_inner_nonneg
    (hu_mem : u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M)
    (hu_min : ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
      costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
        costFunctional d R hR p hp lam beta r b eps0 eta F v)
    {v : HpSpace d R p}
    (hv : v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M) :
    0 ≤ ⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min : HpSpace d R p),
        v - u_min⟫_ℝ := by
  let h₀ : testSubspace d R hR p hp := ⟨v - u_min, sub_mem_testSubspace hv.1 hu_mem.1⟩
  change 0 ≤ ⟪(rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min :
    HpSpace d R p), (h₀ : HpSpace d R p)⟫_ℝ
  rw [inner_rieszGradient]
  exact minimizer_costFunctionalDeriv_nonneg d R hR p hp lam beta r b eps0 eta hbeta hr hb F hF
    f g M u_min hu_mem hu_min hv

/-- Interior Euler--Lagrange equation: if a minimizer $u_{\min}$ of `costFunctional` on
$H \cap \overline{B(M)}$ lies in $H \cap B(M)$, then `rieszGradient ... u_min = 0`. -/
theorem rieszGradient_eq_zero_of_isMinOn_ball
    (hu_ball : u_min ∈ admissibleSet d R hR p hp f g ∩ Metric.ball (0 : HpSpace d R p) M)
    (hu_min : ∀ v ∈ admissibleSet d R hR p hp f g ∩ Metric.closedBall (0 : HpSpace d R p) M,
      costFunctional d R hR p hp lam beta r b eps0 eta F u_min ≤
        costFunctional d R hR p hp lam beta r b eps0 eta F v) :
    rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min = 0 := by
  let grad := rieszGradient d R hR p hp lam beta r b eps0 eta F hF hr hb hbeta u_min
  have hlt : ‖u_min‖ < M := mem_ball_zero_iff.1 hu_ball.2
  let t := (M - ‖u_min‖) / (2 * (‖(grad : HpSpace d R p)‖ + 1))
  have ht : 0 < t := div_pos (sub_pos.2 hlt) (by positivity)
  let v : HpSpace d R p := u_min + (-t) • (grad : HpSpace d R p)
  have hv_ball : v ∈ Metric.closedBall (0 : HpSpace d R p) M := by
    rw [mem_closedBall_zero_iff]
    have ht_bd : t * ‖(grad : HpSpace d R p)‖ ≤ (M - ‖u_min‖) / 2 := by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith only [sub_pos.2 hlt, norm_nonneg (grad : HpSpace d R p)]
    refine (norm_add_le u_min ((-t) • (grad : HpSpace d R p))).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.le]; linarith only [ht_bd, hlt]
  have hineq := minimizer_rieszGradient_inner_nonneg d R hR p hp lam beta r b eps0 eta hbeta hr hb
    F hF f g M u_min ⟨hu_ball.1, ball_subset_closedBall hu_ball.2⟩ hu_min
    ⟨add_mem_admissibleSet hu_ball.1 ((testSubspace d R hR p hp).smul_mem (-t) grad.2), hv_ball⟩
  rw [show v - u_min = (-t) • (grad : HpSpace d R p) from by dsimp only [v]; module,
    inner_smul_right, real_inner_self_eq_norm_sq] at hineq
  exact Subtype.ext (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    (by nlinarith only [hineq, ht]) (sq_nonneg _))))

end VariationalOptimality

end ConvexificationAndMinimizer

end Papers.arxiv_2104_05870
