module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.AuxGreenStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Six-Term Equation-Based Extension and Fourth-Order Reznik Convergence

This module constructs the six-term (`p + q = 4 + 2 = 6`) Cauchy--Kovalevskaya normal Taylor
extension `extOpHom6` and proves end-to-end unconditional $\mathcal{O}(h^4)$ convergence of the
method of difference potentials for the fourth-order compact Helmholtz discretization of North,
Tsynkov, and Turkel (`arXiv:2103.12172v1`, `` line 627), together with
the unconditional $\mathcal{O}(h^3)$ and boundary-layer-improved $\mathcal{O}(h^4)$ theorems for
the five-term operator `extOp`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_12172.normalTaylorPoly5`,
  `Papers.arxiv_2103_12172.norm_normalTaylorPoly5_sub_le`,
  `Papers.arxiv_2103_12172.edgeNormalJet5`,
  `Papers.arxiv_2103_12172.edgeNormalJet5Hom`,
  `Papers.arxiv_2103_12172.extOpHom6`:
  fifth-order Cauchy--Kovalevskaya normal Taylor jet and six-term extension operator.
* `Papers.arxiv_2103_12172.extOpHom6_error_bound_of_dist_le`,
  `Papers.arxiv_2103_12172.reznik_diffPotential_fourth_order_bound`,
  `Papers.arxiv_2103_12172.reznik_diffPotential_paperBaseGridSets_fourth_order`,
  `Papers.arxiv_2103_12172.reznik_diffPotential_paperBaseGridSets_fourth_order_uniform`:
  sixth-order boundary extension bound and end-to-end unconditional $\mathcal{O}(h^4)$ Reznik
  convergence for `paperBaseGridSets`.
* `Papers.arxiv_2103_12172.reznik_extOp_third_order_bound`,
  `Papers.arxiv_2103_12172.reznik_extOp_fourth_order_of_boundary_layer`:
  unconditional $\mathcal{O}(h^3)$ and boundary-layer $\mathcal{O}(h^4)$ bounds for the five-term
  extension `extOp`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (line 627, discussing $p + q = 6$ terms vs. $5$-term extension).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Interval Laplacian Topology

namespace Papers.arxiv_2103_12172

/-! ### 1. Six-Term Cauchy--Kovalevskaya Extension and End-to-End $\mathcal{O}(h^4)$ Convergence -/

/-- Fifth-degree six-term normal Taylor polynomial
`normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ ρ + (ρ⁵ / 120) d₅` (`p + q = 4 + 2 = 6` terms). -/
noncomputable def normalTaylorPoly5 (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) (ρ : ℝ) : ℂ :=
  normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ ρ + ((ρ : ℂ) ^ 5 / 120) * d₅

/-- Definitional unfolding of `normalTaylorPoly5`. -/
theorem normalTaylorPoly5_def (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) (ρ : ℝ) :
    normalTaylorPoly5 d₀ d₁ d₂ d₃ d₄ d₅ ρ =
      normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ ρ + ((ρ : ℂ) ^ 5 / 120) * d₅ := by rfl

@[simp, grind =]
theorem normalTaylorPoly5_zero (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) :
    normalTaylorPoly5 d₀ d₁ d₂ d₃ d₄ d₅ 0 = d₀ := by simp [normalTaylorPoly5_def]

@[simp, grind =]
theorem normalTaylorPoly5_zero_jets (ρ : ℝ) :
    normalTaylorPoly5 0 0 0 0 0 0 ρ = 0 := by simp [normalTaylorPoly5_def]

theorem normalTaylorPoly5_add (a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℂ) (ρ : ℝ) :
    normalTaylorPoly5 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) (a₅ + b₅) ρ =
      normalTaylorPoly5 a₀ a₁ a₂ a₃ a₄ a₅ ρ + normalTaylorPoly5 b₀ b₁ b₂ b₃ b₄ b₅ ρ := by
  rw [normalTaylorPoly5_def, normalTaylorPoly5_def, normalTaylorPoly5_def, normalTaylorPoly4_add]
  ring

theorem normalTaylorPoly5_sub (a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℂ) (ρ : ℝ) :
    normalTaylorPoly5 (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) (a₅ - b₅) ρ =
      normalTaylorPoly5 a₀ a₁ a₂ a₃ a₄ a₅ ρ - normalTaylorPoly5 b₀ b₁ b₂ b₃ b₄ b₅ ρ := by
  rw [normalTaylorPoly5_def, normalTaylorPoly5_def, normalTaylorPoly5_def, normalTaylorPoly4_sub]
  ring

theorem normalTaylorPoly5_smul (c d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) (ρ : ℝ) :
    normalTaylorPoly5 (c * d₀) (c * d₁) (c * d₂) (c * d₃) (c * d₄) (c * d₅) ρ =
      c * normalTaylorPoly5 d₀ d₁ d₂ d₃ d₄ d₅ ρ := by
  rw [normalTaylorPoly5_def, normalTaylorPoly5_def, normalTaylorPoly4_smul]; ring

@[simp, grind =]
theorem normalTaylorPoly5_neg_dist (d₀ d₁ d₂ d₃ d₄ d₅ : ℂ) (ρ : ℝ) :
    normalTaylorPoly5 d₀ (-d₁) d₂ (-d₃) d₄ (-d₅) (-ρ) =
      normalTaylorPoly5 d₀ d₁ d₂ d₃ d₄ d₅ ρ := by
  rw [normalTaylorPoly5_def, normalTaylorPoly5_def, normalTaylorPoly4_neg_dist, Complex.ofReal_neg]
  ring

theorem normalTaylorPoly5_eq_sum_range (d : ℕ → ℂ) (ρ : ℝ) :
    normalTaylorPoly5 (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) ρ =
      ∑ r ∈ Finset.range 6, (((r.factorial : ℝ)⁻¹ * ρ ^ r) : ℝ) • d r := by
  rw [Finset.sum_range_succ, ← normalTaylorPoly4_eq_sum_range d ρ, normalTaylorPoly5_def]
  have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac, Complex.real_smul]; push_cast; ring

private lemma norm_normalTaylorPoly5_sub_le_of_pos {φ : ℝ → ℂ} {ρ M₆ : ℝ} (hρ : 0 < ρ)
    (hφ : ContDiff ℝ 6 φ) (hM₆ : ∀ t ∈ Icc 0 ρ, ‖iteratedDeriv 6 φ t‖ ≤ M₆) :
    ‖normalTaylorPoly5 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) (iteratedDeriv 5 φ 0) ρ - φ ρ‖ ≤
      (M₆ / 720) * ρ ^ 6 := by
  have huniq : UniqueDiffOn ℝ (Icc 0 ρ) := uniqueDiffOn_Icc hρ
  have hcd_on : ContDiffOn ℝ ((5 + 1 : ℕ)) φ (uIcc 0 ρ) := by
    rw [uIcc_of_le hρ.le]; exact hφ.contDiffOn
  have hrem := taylor_integral_remainder (x₀ := 0) (x := ρ) (n := 5) hcd_on
  rw [uIcc_of_le hρ.le] at hrem
  have heval : taylorWithinEval φ 5 (Icc 0 ρ) 0 ρ =
      normalTaylorPoly5 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) (iteratedDeriv 5 φ 0) ρ := by
    rw [taylor_within_apply]
    have hsum : (∑ k ∈ Finset.range (5 + 1),
          ((↑k.factorial)⁻¹ * (ρ - 0) ^ k) • iteratedDerivWithin k φ (Icc 0 ρ) 0) =
        ∑ r ∈ Finset.range 6, (((r.factorial : ℝ)⁻¹ * ρ ^ r) : ℝ) • iteratedDeriv r φ 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ 6 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) (by norm_num)
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv huniq
        ((hφ.of_le (by exact_mod_cast hr_le)).contDiffAt) (left_mem_Icc.mpr hρ.le)]
    rw [hsum, ← normalTaylorPoly5_eq_sum_range (fun r ↦ iteratedDeriv r φ 0) ρ]
    simp only [iteratedDeriv_zero]
  rw [heval] at hrem; rw [norm_sub_rev, hrem]
  let g : ℝ → ℂ := fun t ↦
    (((ρ - t) ^ 5 / ((5 : ℕ).factorial : ℝ)) : ℝ) • iteratedDerivWithin 6 φ (Icc 0 ρ) t
  have hg_cont : ContinuousOn g (Icc 0 ρ) := by
    change ContinuousOn ((fun t : ℝ ↦ (ρ - t) ^ 5 / ((5 : ℕ).factorial : ℝ)) •
      iteratedDerivWithin 6 φ (Icc 0 ρ)) (Icc 0 ρ)
    exact ContinuousOn.smul (by fun_prop)
      (hφ.contDiffOn.continuousOn_iteratedDerivWithin le_rfl huniq)
  have hmaj_cont : ContinuousOn (fun t : ℝ ↦ ((ρ - t) ^ 5 / 120) * M₆) (Icc 0 ρ) := by fun_prop
  have hg_norm_le : ∀ t ∈ Icc 0 ρ, ‖g t‖ ≤ ((ρ - t) ^ 5 / 120) * M₆ := fun t ht ↦ by
    dsimp only [g]
    have hsub_nn : 0 ≤ (ρ - t) ^ 5 / 120 :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) 5) (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hφ.contDiffAt ht, norm_smul, Real.norm_eq_abs,
      show ((5 : ℕ).factorial : ℝ) = 120 by norm_num [Nat.factorial], abs_of_nonneg hsub_nn]
    exact mul_le_mul_of_nonneg_left (hM₆ t ht) hsub_nn
  have hint_norm : ‖∫ t in (0 : ℝ)..ρ, g t‖ ≤ ∫ t in (0 : ℝ)..ρ, ((ρ - t) ^ 5 / 120) * M₆ :=
    (intervalIntegral.norm_integral_le_integral_norm hρ.le).trans
      (intervalIntegral.integral_mono_on hρ.le (hg_cont.norm.intervalIntegrable_of_Icc hρ.le)
        (hmaj_cont.intervalIntegrable_of_Icc hρ.le) hg_norm_le)
  have hprim : ∫ t in (0 : ℝ)..ρ, ((ρ - t) ^ 5 / 120) * M₆ = (M₆ / 720) * ρ ^ 6 := by
    let F : ℝ → ℝ := fun t ↦ -(M₆ / 720) * (ρ - t) ^ 6
    have hF : ∀ t ∈ uIcc (0 : ℝ) ρ, HasDerivAt F (((ρ - t) ^ 5 / 120) * M₆) t := fun t _ ↦
      ((((hasDerivAt_id t).const_sub ρ).pow 6).const_mul (-(M₆ / 720))).congr_deriv
        (by simp only [id]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (by rw [← uIcc_of_le hρ.le] at hmaj_cont; exact hmaj_cont.intervalIntegrable)]
    dsimp only [F]; ring
  exact hint_norm.trans_eq hprim

/-- **Sharp Sixth-Derivative Taylor Remainder Bound**: for any `C⁶` function `φ : ℝ → ℂ` and signed
normal displacement `ρ : ℝ`, if `‖φ⁽⁶⁾(t)‖ ≤ M₆` along `uIcc 0 ρ`, then the truncation error of
`normalTaylorPoly5` is bounded by `(M₆ / 720) * |ρ| ^ 6`. -/
theorem norm_normalTaylorPoly5_sub_le {φ : ℝ → ℂ} {ρ M₆ : ℝ} (hφ : ContDiff ℝ 6 φ)
    (hM₆ : ∀ t ∈ uIcc 0 ρ, ‖iteratedDeriv 6 φ t‖ ≤ M₆) :
    ‖normalTaylorPoly5 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) (iteratedDeriv 5 φ 0) ρ - φ ρ‖ ≤
      (M₆ / 720) * |ρ| ^ 6 := by
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · let ψ : ℝ → ℂ := fun t ↦ φ (-t)
    have hM₆' : ∀ t ∈ Icc 0 (-ρ), ‖iteratedDeriv 6 ψ t‖ ≤ M₆ := fun t ht ↦ by
      have hmem : -t ∈ uIcc 0 ρ := by
        rw [uIcc_of_ge hneg.le]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show iteratedDeriv 6 ψ t = (-1 : ℝ) ^ 6 • iteratedDeriv 6 φ (-t) from
        iteratedDeriv_comp_neg 6 φ t, norm_smul, Real.norm_eq_abs]
      simpa using hM₆ (-t) hmem
    have hb := norm_normalTaylorPoly5_sub_le_of_pos (neg_pos.mpr hneg) (hφ.comp contDiff_neg) hM₆'
    have hψ0 : (φ ∘ fun p : ℝ ↦ -p) 0 = φ 0 := by simp
    have hψρ : (φ ∘ fun p : ℝ ↦ -p) (-ρ) = φ ρ := by simp
    have hcomp_eq : (φ ∘ fun p : ℝ ↦ -p) = fun t : ℝ ↦ φ (-t) := rfl
    have hd1 : iteratedDeriv 1 (φ ∘ fun p : ℝ ↦ -p) 0 = -iteratedDeriv 1 φ 0 := by
      rw [hcomp_eq]; simpa using iteratedDeriv_comp_neg 1 φ 0
    have hd2 : iteratedDeriv 2 (φ ∘ fun p : ℝ ↦ -p) 0 = iteratedDeriv 2 φ 0 := by
      rw [hcomp_eq]; simpa using iteratedDeriv_comp_neg 2 φ 0
    have hd3 : iteratedDeriv 3 (φ ∘ fun p : ℝ ↦ -p) 0 = -iteratedDeriv 3 φ 0 := by
      rw [hcomp_eq, iteratedDeriv_comp_neg 3 φ 0]; norm_num
    have hd4 : iteratedDeriv 4 (φ ∘ fun p : ℝ ↦ -p) 0 = iteratedDeriv 4 φ 0 := by
      rw [hcomp_eq, iteratedDeriv_comp_neg 4 φ 0]; norm_num
    have hd5 : iteratedDeriv 5 (φ ∘ fun p : ℝ ↦ -p) 0 = -iteratedDeriv 5 φ 0 := by
      rw [hcomp_eq, iteratedDeriv_comp_neg 5 φ 0]; norm_num
    rw [hψ0, hd1, hd2, hd3, hd4, hd5, normalTaylorPoly5_neg_dist, hψρ] at hb
    rwa [abs_of_neg hneg]
  · simp
  · rw [abs_of_pos hpos]
    exact norm_normalTaylorPoly5_sub_le_of_pos hpos hφ fun t ht ↦ by
      rw [uIcc_of_le hpos.le] at hM₆; exact hM₆ t ht

/-- Homogeneous fifth Cauchy--Kovalevskaya normal derivative jet
`ξ₁⁽⁴⁾(t) + 2 k² ξ₁''(t) + k⁴ ξ₁(t)` along a straight boundary segment. -/
noncomputable def edgeNormalJet5Hom (k : ℂ) (ξ₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  iteratedDeriv 4 ξ₁ t + 2 * k ^ 2 * iteratedDeriv 2 ξ₁ t + k ^ 4 * ξ₁ t

/-- Definitional unfolding of `edgeNormalJet5Hom`. -/
theorem edgeNormalJet5Hom_def (k : ℂ) (ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet5Hom k ξ₁ t =
      iteratedDeriv 4 ξ₁ t + 2 * k ^ 2 * iteratedDeriv 2 ξ₁ t + k ^ 4 * ξ₁ t := by rfl

/-- Full (inhomogeneous) fifth Cauchy--Kovalevskaya normal derivative jet
`(∂_n³ f - ∂_τ² ∂_n f - k² ∂_n f)(p₀ + t τ) + edgeNormalJet5Hom k ξ₁ t`. -/
noncomputable def edgeNormalJet5 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  iteratedDeriv 3 (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 -
    iteratedDeriv 2 (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (p₀ + s • τ + r • n)) 0) t -
    k ^ 2 * deriv (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 + edgeNormalJet5Hom k ξ₁ t

/-- Definitional unfolding of `edgeNormalJet5`. -/
theorem edgeNormalJet5_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet5 k f p₀ n τ ξ₁ t =
      iteratedDeriv 3 (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 -
        iteratedDeriv 2 (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (p₀ + s • τ + r • n)) 0) t -
        k ^ 2 * deriv (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 + edgeNormalJet5Hom k ξ₁ t := by rfl

@[simp, grind =]
theorem edgeNormalJet5_zero_source (k : ℂ) (p₀ n τ : EuclideanSpace ℝ (Fin 2))
    (ξ₁ : ℝ → ℂ) (t : ℝ) : edgeNormalJet5 k 0 p₀ n τ ξ₁ t = edgeNormalJet5Hom k ξ₁ t := by
  rw [edgeNormalJet5_def]
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 2),
      deriv (fun r : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℂ) (x + r • n)) 0 = 0 from
    fun _ ↦ deriv_const 0 (0 : ℂ)]
  have hi3 : iteratedDeriv 3 (fun _ : ℝ ↦ (0 : ℂ)) 0 = 0 := by rw [iteratedDeriv_const]; simp
  have hi2 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℂ)) t = 0 := by rw [iteratedDeriv_const]; simp
  change iteratedDeriv 3 (fun _ : ℝ ↦ (0 : ℂ)) 0 -
    iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℂ)) t - k ^ 2 * 0 + edgeNormalJet5Hom k ξ₁ t = _
  rw [hi3, hi2]; ring

/-- **Fifth-Order Invariant Cauchy--Kovalevskaya Identity**: for any `C⁵` field `v` solving
`helmholtzPdeOp k v = f` near `q = p₀ + t • τ` in an orthonormal frame `(n, τ)`, the fifth normal
ray derivative of `v` at `q` equals `edgeNormalJet5 k f p₀ n τ ξ₁ t` where `ξ₁` is the Neumann
trace `s ↦ normalDeriv v n (p₀ + s • τ)`. -/
theorem edgeNormalJet5_eq_iteratedDeriv {v f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p₀ n τ : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (k : ℂ) (t : ℝ) (hv : ContDiff ℝ 5 v)
    (hpde : helmholtzPdeOp k v =ᶠ[𝓝 (p₀ + t • τ)] f) :
    let q := p₀ + t • τ
    let ξ₁ : ℝ → ℂ := fun s ↦ normalDeriv v n (p₀ + s • τ)
    iteratedDeriv 5 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 = edgeNormalJet5 k f p₀ n τ ξ₁ t := by
  intro q ξ₁
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := TauCeti.iteratedFDerivAlong ℝ [n] v
  have hw : ContDiff ℝ 4 w := hv.iteratedFDerivAlong [n] (by norm_num)
  have halong_pde : ∀ {u : EuclideanSpace ℝ (Fin 2) → ℂ}, ContDiff ℝ 2 u →
      helmholtzPdeOp k u =
        TauCeti.iteratedFDerivAlong ℝ [n, n] u +
          TauCeti.iteratedFDerivAlong ℝ [τ, τ] u + (k ^ 2) • u := fun {u} hu ↦ by
    funext x
    rw [helmholtzPdeOp_def, laplacian_eq_orthonormal_ray_sum hn hτ horth hu x,
      iteratedDeriv_ray_eq_along hu le_rfl x n 0, iteratedDeriv_ray_eq_along hu le_rfl x τ 0]
    simp only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl
  let g := helmholtzPdeOp k v
  have hv3 : ContDiff ℝ 3 v := hv.of_le (by norm_num)
  have hvn_cd : ContDiff ℝ 3 (TauCeti.iteratedFDerivAlong ℝ [n, n] v) :=
    hv.iteratedFDerivAlong [n, n] (by norm_num)
  have hvτ_cd : ContDiff ℝ 3 (TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) :=
    hv.iteratedFDerivAlong [τ, τ] (by norm_num)
  have hg_eq : g = TauCeti.iteratedFDerivAlong ℝ [n, n] v +
      TauCeti.iteratedFDerivAlong ℝ [τ, τ] v + (k ^ 2) • v := halong_pde (hv.of_le (by norm_num))
  have hg_cd : ContDiff ℝ 3 g := by
    rw [hg_eq]; exact (hvn_cd.add hvτ_cd).add (hv3.const_smul (k ^ 2))
  have hw_pde_g : helmholtzPdeOp k w = TauCeti.iteratedFDerivAlong ℝ [n] g := by
    funext x
    have hw_exp := congrFun (halong_pde (hw.of_le (by norm_num))) x
    have ha1 := congrFun (TauCeti.iteratedFDerivAlong_add (hvn_cd.add hvτ_cd)
      (hv3.const_smul (k ^ 2)) [n] (by norm_num)) x
    have ha2 := congrFun (TauCeti.iteratedFDerivAlong_add hvn_cd hvτ_cd [n] (by norm_num)) x
    have ha3 := congrFun (TauCeti.iteratedFDerivAlong_const_smul hv3 (k ^ 2) [n] (by norm_num)) x
    have hperm : TauCeti.iteratedFDerivAlong ℝ [τ, τ, n] v x =
        TauCeti.iteratedFDerivAlong ℝ [n, τ, τ] v x :=
      congrFun ((List.perm_append_comm (l₁ := [τ, τ]) (l₂ := [n])).iteratedFDerivAlong_eq hv
        (by norm_num)) x
    have hsplit : TauCeti.iteratedFDerivAlong ℝ [n]
          (TauCeti.iteratedFDerivAlong ℝ [n, n] v +
            TauCeti.iteratedFDerivAlong ℝ [τ, τ] v + (k ^ 2) • v) x =
        TauCeti.iteratedFDerivAlong ℝ [n] (TauCeti.iteratedFDerivAlong ℝ [n, n] v) x +
          TauCeti.iteratedFDerivAlong ℝ [n] (TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) x +
          k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [n] v x := by
      have ha1' : TauCeti.iteratedFDerivAlong ℝ [n]
            (TauCeti.iteratedFDerivAlong ℝ [n, n] v +
              TauCeti.iteratedFDerivAlong ℝ [τ, τ] v + (k ^ 2) • v) x =
          TauCeti.iteratedFDerivAlong ℝ [n]
              (TauCeti.iteratedFDerivAlong ℝ [n, n] v + TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) x +
            TauCeti.iteratedFDerivAlong ℝ [n] ((k ^ 2) • v) x := ha1
      rw [ha1', ha2, Pi.add_apply, ha3, Pi.smul_apply, smul_eq_mul]
    rw [hw_exp, hg_eq]
    change (TauCeti.iteratedFDerivAlong ℝ [n, n] w x +
        TauCeti.iteratedFDerivAlong ℝ [τ, τ] w x) + k ^ 2 * w x = _
    rw [hsplit]
    simp only [w, ← TauCeti.iteratedFDerivAlong_append]
    rw [show [n, n] ++ [n] = [n, n, n] from rfl, show [n] ++ [n, n] = [n, n, n] from rfl,
      show [n] ++ [τ, τ] = [n, τ, τ] from rfl, show [τ, τ] ++ [n] = [τ, τ, n] from rfl, hperm]
  let f_n : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ deriv (fun r : ℝ ↦ f (x + r • n)) 0
  have hpde_w : helmholtzPdeOp k w =ᶠ[𝓝 q] f_n := by
    filter_upwards [hpde.eventuallyEq_nhds] with x hx
    rw [hw_pde_g]
    have hgx : TauCeti.iteratedFDerivAlong ℝ [n] g x = deriv (fun r : ℝ ↦ g (x + r • n)) 0 := by
      simpa only [iteratedDeriv_one, zero_smul, add_zero, List.replicate] using
        (iteratedDeriv_ray_eq_along hg_cd (by norm_num : 1 ≤ 3) x n 0).symm
    have hray_eq : (fun r : ℝ ↦ g (x + r • n)) =ᶠ[𝓝 0] (fun r : ℝ ↦ f (x + r • n)) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ x + r • n) 0 := by fun_prop
      have hx_fun : ∀ᶠ y in 𝓝 x, helmholtzPdeOp k v y = f y := hx
      have hx' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • n), g y = f y := by
        simpa only [zero_smul, add_zero] using hx_fun
      exact hcont.eventually hx'
    rw [hgx, hray_eq.deriv_eq]
  have hj4 := (edgeNormalJets_eq_iteratedDeriv hn hτ horth k t hw hpde_w).2.2.2.2
  have hlhs : iteratedDeriv 5 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 =
      iteratedDeriv 4 (fun ρ : ℝ ↦ w (q + ρ • n)) 0 := by
    rw [iteratedDeriv_ray_eq_along hv le_rfl q n 0, iteratedDeriv_ray_eq_along hw le_rfl q n 0,
      zero_smul, add_zero]
    dsimp only [w]; rw [← TauCeti.iteratedFDerivAlong_append]; rfl
  have hξ₁_eq : (fun s : ℝ ↦ w (p₀ + s • τ)) = ξ₁ := by
    funext s; dsimp only [w, ξ₁]
    rw [normalDeriv_def, TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
  have hd3_eq : iteratedDeriv 2 (fun s : ℝ ↦ f_n (p₀ + t • τ + s • n)) 0 =
      iteratedDeriv 3 (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 := by
    have hfn_shift : (fun s : ℝ ↦ f_n (p₀ + t • τ + s • n)) =
        deriv (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) := by
      funext s; dsimp only [f_n]
      rw [show (fun r : ℝ ↦ f (p₀ + t • τ + s • n + r • n)) =
          fun r : ℝ ↦ (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) (s + r) from
        funext fun r ↦ by rw [add_assoc (p₀ + t • τ), ← add_smul],
        deriv_comp_const_add (fun σ : ℝ ↦ f (p₀ + t • τ + σ • n)) s 0, add_zero]
    rw [hfn_shift, ← iteratedDeriv_succ']
  rw [hlhs, hj4, hξ₁_eq, edgeNormalJet4_def, hd3_eq, edgeNormalJet5_def, edgeNormalJet5Hom_def]
  dsimp only [f_n]; ring

/-- **Homogeneous Fifth Cauchy--Kovalevskaya Identity (`f = 0`)**: for any `C⁵` homogeneous
Helmholtz solution `helmholtzPdeOp k v = 0` near `q = p₀ + t • τ`, the fifth normal derivative at
`q` equals `edgeNormalJet5Hom k ξ₁ t`. -/
theorem edgeNormalJet5Hom_eq_iteratedDeriv {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p₀ n τ : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (k : ℂ) (t : ℝ) (hv : ContDiff ℝ 5 v)
    (hpde : helmholtzPdeOp k v =ᶠ[𝓝 (p₀ + t • τ)] 0) :
    iteratedDeriv 5 (fun ρ : ℝ ↦ v (p₀ + t • τ + ρ • n)) 0 =
      edgeNormalJet5Hom k (fun s ↦ normalDeriv v n (p₀ + s • τ)) t := by
  rw [edgeNormalJet5_eq_iteratedDeriv hn hτ horth k t hv hpde, edgeNormalJet5_zero_source]

/-- Six-term (`p + q = 4 + 2 = 6`) homogeneous square boundary extension operator `extOpHom6`
evaluating `normalTaylorPoly5` on the Cauchy--Kovalevskaya jets of orders `0..5` at each node
`q ∈ γ`. -/
noncomputable def extOpHom6 {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) : ↥γ → ℂ := fun q ↦
  let s := sideIdx q.1
  let t := extSideTangentParam center s (nodeCoord q.1)
  let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
  normalTaylorPoly5 ((ξ s).1 t) ((ξ s).2 t) (-iteratedDeriv 2 (ξ s).1 t - k ^ 2 * (ξ s).1 t)
    (-iteratedDeriv 2 (ξ s).2 t - k ^ 2 * (ξ s).2 t)
    (iteratedDeriv 4 (ξ s).1 t + 2 * k ^ 2 * iteratedDeriv 2 (ξ s).1 t + k ^ 4 * (ξ s).1 t)
    (edgeNormalJet5Hom k (ξ s).2 t) ρ

/-- Definitional unfolding of `extOpHom6`. -/
theorem extOpHom6_def {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) :
    extOpHom6 k center halfSide nodeCoord sideIdx γ ξ = fun q ↦
      let s := sideIdx q.1
      let t := extSideTangentParam center s (nodeCoord q.1)
      let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
      normalTaylorPoly5 ((ξ s).1 t) ((ξ s).2 t) (-iteratedDeriv 2 (ξ s).1 t - k ^ 2 * (ξ s).1 t)
        (-iteratedDeriv 2 (ξ s).2 t - k ^ 2 * (ξ s).2 t)
        (iteratedDeriv 4 (ξ s).1 t + 2 * k ^ 2 * iteratedDeriv 2 (ξ s).1 t + k ^ 4 * (ξ s).1 t)
        (edgeNormalJet5Hom k (ξ s).2 t) ρ := by rfl

@[simp, grind =]
theorem extOpHom6_apply {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (q : ↥γ) :
    extOpHom6 k center halfSide nodeCoord sideIdx γ ξ q =
      let s := sideIdx q.1
      let t := extSideTangentParam center s (nodeCoord q.1)
      let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
      normalTaylorPoly5 ((ξ s).1 t) ((ξ s).2 t) (-iteratedDeriv 2 (ξ s).1 t - k ^ 2 * (ξ s).1 t)
        (-iteratedDeriv 2 (ξ s).2 t - k ^ 2 * (ξ s).2 t)
        (iteratedDeriv 4 (ξ s).1 t + 2 * k ^ 2 * iteratedDeriv 2 (ξ s).1 t + k ^ 4 * (ξ s).1 t)
        (edgeNormalJet5Hom k (ξ s).2 t) ρ := by rfl

/-- Decomposition of `extOpHom6` as `extOpHom` plus the fifth-order normal correction term. -/
theorem extOpHom6_eq_extOpHom_add_fifth {ι : Type*} (k : ℂ) (center : EuclideanSpace ℝ (Fin 2))
    (halfSide : ℝ) (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4)
    (γ : Finset ι) (ξ : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ)) (q : ↥γ) :
    extOpHom6 k center halfSide nodeCoord sideIdx γ ξ q =
      extOpHom k center halfSide nodeCoord sideIdx γ ξ q +
        (((extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1) : ℂ) ^ 5) / 120) *
          edgeNormalJet5Hom k (ξ (sideIdx q.1)).2
            (extSideTangentParam center (sideIdx q.1) (nodeCoord q.1)) := by
  rw [extOpHom6_apply, normalTaylorPoly5_def, extOpHom_apply]

private lemma ray_point_mem_segment_local (p_Γ n : EuclideanSpace ℝ (Fin 2)) {ρ σ : ℝ}
    (hσ : σ ∈ uIcc 0 ρ) : p_Γ + σ • n ∈ segment ℝ p_Γ (p_Γ + ρ • n) := by
  rw [segment_eq_image]
  rcases eq_or_ne ρ 0 with rfl | hρ_ne
  · rw [uIcc_self, mem_singleton_iff] at hσ; exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [hσ]⟩
  · refine ⟨σ / ρ, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
      · rw [uIcc_of_ge hneg.le] at hσ
        exact ⟨div_nonneg_of_nonpos hσ.2 hneg.le, (div_le_one_of_neg hneg).mpr hσ.1⟩
      · rw [uIcc_of_le hpos.le] at hσ; exact ⟨div_nonneg hσ.1 hpos.le, (div_le_one hpos).mpr hσ.2⟩
    · calc (1 - σ / ρ) • p_Γ + (σ / ρ) • (p_Γ + ρ • n)
          = ((1 - σ / ρ) + σ / ρ) • p_Γ + ((σ / ρ) * ρ) • n := by
            rw [smul_add, smul_smul, add_smul]; abel
        _ = p_Γ + σ • n := by rw [sub_add_cancel, one_smul, div_mul_cancel₀ σ hρ_ne]

/-- **Sixth-Order Boundary Extension Accuracy Theorem (`extOpHom6_error_bound`)**: for any `C⁶`
homogeneous Helmholtz solution `helmholtzPdeOp k u = 0` on an open set `U` containing the boundary
footpoint `p_Γ(q)` with `‖D⁶ u‖ ≤ M₆` along `segment ℝ p_Γ(q) (nodeCoord q.1)`, the six-term
extension `extOpHom6` satisfies
`‖extOpHom6 ... (squareCauchyTrace center halfSide u) q - u (nodeCoord q.1)‖ ≤
(M₆ / 720) * |ρ(q)| ^ 6`. -/
theorem extOpHom6_error_bound {ι : Type*} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) (q : ↥γ)
    (hu : ContDiff ℝ 6 u) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U)
    (hp_foot : extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1) ∈ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = 0) {M₆ : ℝ}
    (hM₆ : ∀ p ∈ segment ℝ (extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1))
      (nodeCoord q.1), ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆) :
    ‖extOpHom6 k center halfSide nodeCoord sideIdx γ (squareCauchyTrace center halfSide u) q -
        u (nodeCoord q.1)‖ ≤
      (M₆ / 720) * |extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)| ^ 6 := by
  let s := sideIdx q.1; let p₀ := extSideOrigin center halfSide s
  let n := extSideNormal s; let τ := extSideTangent s
  let t := extSideTangentParam center s (nodeCoord q.1)
  let ρ := extSideSignedDist center halfSide s (nodeCoord q.1)
  let p_Γ := extSideFootpoint center halfSide s (nodeCoord q.1)
  have hp_Γ_eq : p₀ + t • τ = p_Γ := (extSideFootpoint_def center halfSide s (nodeCoord q.1)).symm
  have hp_eq : p_Γ + ρ • n = nodeCoord q.1 :=
    extSideFootpoint_add_signedDist_smul center halfSide s (nodeCoord q.1)
  have hpde_nhds : helmholtzPdeOp k u =ᶠ[𝓝 (p₀ + t • τ)] 0 := by
    rw [hp_Γ_eq]; filter_upwards [hU_open.mem_nhds hp_foot] with x hx using hpde x hx
  obtain ⟨hj0, hj1, hj2, hj3, hj4⟩ := edgeNormalJets_eq_iteratedDeriv
    (norm_extSideNormal s) (norm_extSideTangent s) (inner_extSideNormal_extSideTangent s)
    k t (hu.of_le (by norm_num)) hpde_nhds
  have hj5 := edgeNormalJet5Hom_eq_iteratedDeriv
    (norm_extSideNormal s) (norm_extSideTangent s) (inner_extSideNormal_extSideTangent s)
    k t (hu.of_le (by norm_num)) hpde_nhds
  let φ : ℝ → ℂ := fun σ ↦ u (p_Γ + σ • n)
  have hφ : ContDiff ℝ 6 φ := hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_eq : (fun σ : ℝ ↦ u (p₀ + t • τ + σ • n)) = φ := by
    funext σ; dsimp only [φ]; rw [hp_Γ_eq]
  rw [hφ_eq, edgeNormalJet0_def] at hj0; rw [hφ_eq, edgeNormalJet1_def] at hj1
  rw [hφ_eq, edgeNormalJet2_def, Pi.zero_apply, zero_sub] at hj2
  have hd0 : deriv (fun σ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℂ) (p₀ + t • τ + σ • n)) 0 = 0 :=
    deriv_const 0 (0 : ℂ)
  rw [hφ_eq, edgeNormalJet3_def, hd0, zero_sub] at hj3
  have hi2_n : iteratedDeriv 2
      (fun σ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℂ) (p₀ + t • τ + σ • n)) 0 = 0 := by
    rw [show (fun σ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℂ) (p₀ + t • τ + σ • n)) =
      fun _ ↦ (0 : ℂ) from rfl, iteratedDeriv_const]; simp
  have hi2_t : iteratedDeriv 2
      (fun σ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℂ) (p₀ + σ • τ)) t = 0 := by
    rw [show (fun σ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℂ) (p₀ + σ • τ)) =
      fun _ ↦ (0 : ℂ) from rfl, iteratedDeriv_const]; simp
  rw [hφ_eq, edgeNormalJet4_def, hi2_n, hi2_t, Pi.zero_apply, sub_zero, mul_zero, sub_zero,
    zero_add] at hj4
  rw [hφ_eq] at hj5
  have hext_eq : extOpHom6 k center halfSide nodeCoord sideIdx γ
        (squareCauchyTrace center halfSide u) q =
      normalTaylorPoly5 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) (iteratedDeriv 5 φ 0) ρ := by
    rw [extOpHom6_apply]; dsimp only; rw [squareCauchyTrace_def]
    dsimp only [s, p₀, n, τ, t, ρ] at hj0 hj1 hj2 hj3 hj4 hj5 ⊢
    rw [← hj5, ← hj4, ← hj3, ← hj2, ← hj1, ← hj0, iteratedDeriv_zero]
  have hu_eq : u (nodeCoord q.1) = φ ρ := by dsimp only [φ]; rw [hp_eq]
  rw [hext_eq, hu_eq]
  refine norm_normalTaylorPoly5_sub_le hφ fun σ hσ ↦ ?_
  rw [iteratedDeriv_ray_eq_along hu le_rfl p_Γ n σ]
  have hb := norm_iteratedFDeriv_along_le 0 (List.replicate 6 n)
    (by simpa [List.length_replicate] using hu)
    (fun w hw ↦ by rw [(List.mem_replicate.mp hw).2, norm_extSideNormal]) (p_Γ + σ • n)
  rw [List.length_replicate, norm_iteratedFDeriv_zero] at hb
  have hseg : p_Γ + σ • n ∈ segment ℝ p_Γ (nodeCoord q.1) := by
    rw [← hp_eq]; exact ray_point_mem_segment_local p_Γ n hσ
  exact hb.trans (hM₆ (p_Γ + σ • n) hseg)

/-- Convex-neighborhood corollary of `extOpHom6_error_bound`. -/
theorem extOpHom6_error_bound_of_convex {ι : Type*} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι) (q : ↥γ)
    (hu : ContDiff ℝ 6 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hp_foot : extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1) ∈ U)
    (hp_node : nodeCoord q.1 ∈ U) (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = 0)
    {M₆ : ℝ} (hM₆ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆) :
    ‖extOpHom6 k center halfSide nodeCoord sideIdx γ (squareCauchyTrace center halfSide u) q -
        u (nodeCoord q.1)‖ ≤
      (M₆ / 720) * |extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)| ^ 6 :=
  extOpHom6_error_bound k center halfSide nodeCoord sideIdx γ q hu hU_open hp_foot hpde
    fun p hp ↦ hM₆ p (hU_conv.segment_subset hp_foot hp_node hp)

/-- Uniform `(M₆ * C ^ 6 / 720) * h ^ 6` error bound for `extOpHom6` on boundary nodes within
normal distance `C * h` of the continuous boundary. -/
theorem extOpHom6_error_bound_of_dist_le {ι : Type*} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : ι → EuclideanSpace ℝ (Fin 2)) (sideIdx : ι → Fin 4) (γ : Finset ι)
    (hu : ContDiff ℝ 6 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp k u p = 0) {M₆ C h : ℝ} (_hM₆_nn : 0 ≤ M₆)
    (hM₆ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆)
    (hγ_mem : ∀ q : ↥γ,
      extSideFootpoint center halfSide (sideIdx q.1) (nodeCoord q.1) ∈ U ∧ nodeCoord q.1 ∈ U)
    (hγ_dist : ∀ q : ↥γ,
      |extSideSignedDist center halfSide (sideIdx q.1) (nodeCoord q.1)| ≤ C * h) (q : ↥γ) :
    ‖extOpHom6 k center halfSide nodeCoord sideIdx γ (squareCauchyTrace center halfSide u) q -
        u (nodeCoord q.1)‖ ≤ (M₆ * C ^ 6 / 720) * h ^ 6 := by
  have hb := extOpHom6_error_bound_of_convex k center halfSide nodeCoord sideIdx γ q hu hU_open
    hU_conv (hγ_mem q).1 (hγ_mem q).2 hpde hM₆
  exact hb.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hγ_dist q) 6)
    (by positivity)).trans_eq (by ring))

private lemma interior_compact_residual_le {M N : ℕ} {G : SubdomainGridSets M N}
    {x₀ y₀ h k M₆ : ℝ} (hh : 0 < h) {u f : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 6 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hpde : ∀ p ∈ U, helmholtzPdeOp (k : ℂ) u p = f p)
    (hM₆ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆)
    (hcell_U : ∀ r ∈ G.Mplus, ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0 - (x₀ + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h →
        |x 1 - (y₀ + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h → x ∈ U)
    {r : Fin M × Fin N} (hr : r ∈ G.Mplus) :
    ‖compactHelmholtzLHS h (k : ℂ) (sampleGrid x₀ y₀ h u) r -
        compactHelmholtzRHS (sampleGrid x₀ y₀ h f) r‖ ≤ ((23 / 180) * M₆) * h ^ 4 := by
  rw [compactHelmholtzLHS_sampleGrid, compactHelmholtzRHS_sampleGrid]
  let f_u : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Δ u x + (k : ℂ) ^ 2 * u x
  have hf_eq : ∀ (dm dn : ℤ), |dm| ≤ 1 → |dn| ≤ 1 →
      sampleZ x₀ y₀ h f ((r.1.1 : ℤ) + 1 + dm, (r.2.1 : ℤ) + 1 + dn) =
        sampleZ x₀ y₀ h f_u ((r.1.1 : ℤ) + 1 + dm, (r.2.1 : ℤ) + 1 + dn) := fun dm dn hdm hdn ↦ by
    rw [sampleZ_apply, sampleZ_apply]
    have hmem : gridPoint2D x₀ y₀ h ((r.1.1 : ℤ) + 1 + dm) ((r.2.1 : ℤ) + 1 + dn) ∈ U := by
      refine hcell_U r hr _ ?_ ?_
      · rw [gridPoint2D_zero]; push_cast
        rw [show x₀ + ((r.1.1 : ℝ) + 1 + (dm : ℝ)) * h - (x₀ + ((r.1.1 : ℝ) + 1) * h) =
          (dm : ℝ) * h by ring, abs_mul, abs_of_pos hh]
        exact mul_le_of_le_one_left hh.le (by exact_mod_cast hdm)
      · rw [gridPoint2D_one]; push_cast
        rw [show y₀ + ((r.2.1 : ℝ) + 1 + (dn : ℝ)) * h - (y₀ + ((r.2.1 : ℝ) + 1) * h) =
          (dn : ℝ) * h by ring, abs_mul, abs_of_pos hh]
        exact mul_le_of_le_one_left hh.le (by exact_mod_cast hdn)
    dsimp only [f_u]; rw [← helmholtzPdeOp_def, hpde _ hmem]
  have hrhs_eq : compactHelmholtzRHSZ (sampleZ x₀ y₀ h f) ((r.1.1 : ℤ) + 1, (r.2.1 : ℤ) + 1) =
      compactHelmholtzRHSZ (sampleZ x₀ y₀ h f_u) ((r.1.1 : ℤ) + 1, (r.2.1 : ℤ) + 1) := by
    rw [compactHelmholtzRHSZ_def, compactHelmholtzRHSZ_def]
    have h00 := hf_eq 0 0 (by decide) (by decide); have h10 := hf_eq 1 0 (by decide) (by decide)
    have hm10 := hf_eq (-1) 0 (by decide) (by decide)
    have h01 := hf_eq 0 1 (by decide) (by decide); have h0m1 := hf_eq 0 (-1) (by decide) (by decide)
    simp only [add_zero] at h00 h10 hm10 h01 h0m1
    rw [show (r.1.1 : ℤ) + 1 - 1 = (r.1.1 : ℤ) + 1 + (-1) by ring,
      show (r.2.1 : ℤ) + 1 - 1 = (r.2.1 : ℤ) + 1 + (-1) by ring, h00, h10, hm10, h01, h0m1]
  rw [hrhs_eq]
  exact compactHelmholtz_truncation_bound hu (k : ℂ) x₀ y₀ hh
    ((r.1.1 : ℤ) + 1) ((r.2.1 : ℤ) + 1) fun x hx0 hx1 ↦ hM₆ x (hcell_U r hr x hx0 hx1)

/-- **End-to-End Unconditional Reznik $\mathcal{O}(h^4)$ Convergence Theorem**: on any collared
subdomain grid `G` inside a rectangular auxiliary grid (`0 < h ≤ 1`, `((M : ℝ) + 1) * h ≤ 2 * Lx`,
`2 * Ly = ((N : ℝ) + 1) * h`, `k ≠ 0`), for any `C⁶` homogeneous Helmholtz solution
`helmholtzPdeOp (k : ℂ) u = 0` on an open convex domain `U` containing the interior stencil cells
and boundary footpoints, the difference potential driven by the six-term extension `extOpHom6`
converges to `sampleGrid x₀ y₀ h u` at fourth order `O(h ^ 4)` at every node `q ∈ G.Nplus`. -/
theorem reznik_diffPotential_fourth_order_bound {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {Lx Ly x₀ y₀ h k M₆ C_γ : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 6 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp (k : ℂ) u p = 0)
    (hM₆_nn : 0 ≤ M₆) (hM₆ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆)
    (hcell_U : ∀ r ∈ G.Mplus, ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0 - (x₀ + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h →
        |x 1 - (y₀ + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h → x ∈ U)
    (hγ_mem : ∀ r : ↥G.gamma,
      extSideFootpoint center halfSide (sideIdx r.1) (gridPoint2D x₀ y₀ h r.1.1.1 r.1.2.1) ∈ U ∧
        gridPoint2D x₀ y₀ h r.1.1.1 r.1.2.1 ∈ U)
    (hγ_dist : ∀ r : ↥G.gamma,
      |extSideSignedDist center halfSide (sideIdx r.1)
        (gridPoint2D x₀ y₀ h r.1.1.1 r.1.2.1)| ≤ C_γ * h)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    let nodeCoord := fun r : Fin (M + 2) × Fin (N + 2) ↦ gridPoint2D x₀ y₀ h r.1.1 r.2.1
    ‖diffPotential G h k hh hk
        (extOpHom6 (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
          (squareCauchyTrace center halfSide u)) q -
      sampleGrid x₀ y₀ h u q‖ ≤
      reznikErrorConst Lx Ly k (M₆ * C_γ ^ 6 / 720) ((23 / 180) * M₆) * h ^ 4 := by
  intro nodeCoord
  have h_ext : ∀ r : ↥G.gamma,
      ‖extOpHom6 (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
          (squareCauchyTrace center halfSide u) r - sampleGrid x₀ y₀ h u r.1‖ ≤
        (M₆ * C_γ ^ 6 / 720) * h ^ (4 + 2) := fun r ↦ by
    rw [sampleGrid_apply]
    exact extOpHom6_error_bound_of_dist_le (k : ℂ) center halfSide nodeCoord sideIdx G.gamma hu
      hU_open hU_conv hpde hM₆_nn hM₆ hγ_mem hγ_dist r
  have h_int : ∀ r ∈ G.Mplus,
      ‖compactHelmholtzLHS h (k : ℂ) (sampleGrid x₀ y₀ h u) r‖ ≤ ((23 / 180) * M₆) * h ^ 4 :=
    fun r hr ↦ by
      have h0 : sampleGrid (P := M + 2) (Q := N + 2) x₀ y₀ h
          (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 := by
        funext p; rw [sampleGrid_apply, Pi.zero_apply, Pi.zero_apply]
      simpa only [h0, compactHelmholtzRHS_zero, Pi.zero_apply, sub_zero] using
        interior_compact_residual_le (G := G) hh hu (f := 0) hpde hM₆ hcell_U hr
  exact reznik_error_bound_of_order_hom hG 4 hLx hLy hh hh1 hk hM hN
    (by positivity) (by positivity) (sampleGrid x₀ y₀ h u) _ h_ext h_int hq

/-! ### 2. Concrete Geometry and $\mathcal{O}(h^4)$ Specialization on `paperBaseGridSets` -/

private lemma abs_extSideSignedDist_zero_one (s : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    |extSideSignedDist 0 1 s p| =
      match s with
      | ⟨0, _⟩ => |p 1 + 1| | ⟨1, _⟩ => |p 0 - 1|
      | ⟨2, _⟩ => |p 1 - 1| | ⟨3, _⟩ => |p 0 + 1| := by
  fin_cases s
  · rw [extSideSignedDist_def, sub_zero, extSideNormal_def, e₂_def, inner_neg_right,
      EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul]
    rw [show -p 1 - 1 = -(p 1 + 1) by ring, abs_neg]
  · rw [extSideSignedDist_def, sub_zero, extSideNormal_def, e₁_def,
      EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul]
  · rw [extSideSignedDist_def, sub_zero, extSideNormal_def, e₂_def,
      EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul]
  · rw [extSideSignedDist_def, sub_zero, extSideNormal_def, e₁_def, inner_neg_right,
      EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul]
    rw [show -p 0 - 1 = -(p 0 + 1) by ring, abs_neg]

/-- `closestSquareSide p` minimizes `|extSideSignedDist 0 1 s p|` across all four square sides
`s : Fin 4`. -/
theorem closestSquareSide_signedDist_le (p : EuclideanSpace ℝ (Fin 2)) (s : Fin 4) :
    |extSideSignedDist 0 1 (closestSquareSide p) p| ≤ |extSideSignedDist 0 1 s p| := by
  classical
  let d0 := |p 1 + 1|; let d1 := |p 0 - 1|; let d2 := |p 1 - 1|; let d3 := |p 0 + 1|
  rw [closestSquareSide_def]; dsimp only
  split_ifs with h0 h1 h2
  · fin_cases s <;> simp only [abs_extSideSignedDist_zero_one] <;> linarith [h0.1, h0.2.1, h0.2.2]
  · have hd0 : d1 ≤ d0 := by
      by_contra hlt; push Not at hlt; exact h0 ⟨hlt.le, h1.1.trans' hlt.le, h1.2.trans' hlt.le⟩
    fin_cases s <;> simp only [abs_extSideSignedDist_zero_one] <;> linarith [h1.1, h1.2, hd0]
  · have hd1 : d2 ≤ d1 := by
      by_contra hlt; push Not at hlt; exact h1 ⟨hlt.le, hlt.le.trans h2⟩
    have hd0 : d2 ≤ d0 := by
      by_contra hlt; push Not at hlt; exact h0 ⟨hlt.le.trans hd1, hlt.le, hlt.le.trans h2⟩
    fin_cases s <;> simp only [abs_extSideSignedDist_zero_one] <;> linarith [hd0, hd1, h2]
  · have hd2 : d3 ≤ d2 := le_of_not_ge h2
    have hd1 : d3 ≤ d1 := by by_contra hlt; push Not at hlt; exact h1 ⟨hlt.le.trans hd2, hlt.le⟩
    have hd0 : d3 ≤ d0 := by
      by_contra hlt; push Not at hlt; exact h0 ⟨hlt.le.trans hd1, hlt.le.trans hd2, hlt.le⟩
    fin_cases s <;> simp only [abs_extSideSignedDist_zero_one] <;> linarith [hd0, hd1, hd2]

private lemma nat_coord_sub_succ_abs_le {a b : ℕ} (h1 : a ≤ b) (h2 : b ≤ a + 2) :
    |(b : ℝ) - ((a : ℝ) + 1)| ≤ 1 := by
  have h1' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h1
  have h2' : (b : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h2'; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every discrete boundary node `q ∈ (paperBaseGridSets L N).gamma` lies within signed normal
distance `h = 2 * L / (N + 1)` (hence `≤ 2 * h`) of its closest side of `baseSquare = (-1, 1)²`. -/
theorem paperBaseGridSets_gamma_signedDist_le {L : ℝ} (hL : 0 < L) (N : ℕ)
    (q : ↥(paperBaseGridSets L N).gamma) :
    let h := 2 * L / ((N : ℝ) + 1)
    |extSideSignedDist 0 1 (closestSquareSide (baseAuxNodeCoord L h q.1))
        (baseAuxNodeCoord L h q.1)| ≤ h := by
  intro h
  have hh : 0 < h := by dsimp only [h]; positivity
  obtain ⟨hqP, hqM⟩ := ((paperBaseGridSets L N).mem_gamma q.1).mp q.2
  obtain ⟨pP, hpP, hstP⟩ := ((paperBaseGridSets L N).mem_Nplus q.1).mp hqP
  obtain ⟨pM, hpM, hstM⟩ := ((paperBaseGridSets L N).mem_Nminus q.1).mp hqM
  rw [mem_paperBaseGridSets_Mplus, baseSquare_def, mem_openRect,
    gridPoint2D_zero, gridPoint2D_one] at hpP
  rw [(paperBaseGridSets L N).mem_Mminus, mem_paperBaseGridSets_Mplus, baseSquare_def,
    mem_openRect, gridPoint2D_zero, gridPoint2D_one] at hpM
  rw [inStencil3x3_iff] at hstP hstM
  let pq := baseAuxNodeCoord L h q.1
  have hpq0 : pq 0 = -L + (q.1.1.1 : ℝ) * h := by
    dsimp only [pq]; rw [baseAuxNodeCoord_def, gridPoint2D_zero, Int.cast_natCast]
  have hpq1 : pq 1 = -L + (q.1.2.1 : ℝ) * h := by
    dsimp only [pq]; rw [baseAuxNodeCoord_def, gridPoint2D_one, Int.cast_natCast]
  have hdiff_coord : ∀ (a b : ℕ), a ≤ b → b ≤ a + 2 →
      |(-L + (b : ℝ) * h) - (-L + (((a : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h := fun a b hab1 hab2 ↦ by
    push_cast
    rw [show (-L + (b : ℝ) * h) - (-L + ((a : ℝ) + 1) * h) = ((b : ℝ) - ((a : ℝ) + 1)) * h by ring,
      abs_mul, abs_of_pos hh]
    exact mul_le_of_le_one_left hh.le (nat_coord_sub_succ_abs_le hab1 hab2)
  have hdP0 := abs_le.mp (hdiff_coord pP.1.1 q.1.1.1 hstP.1 hstP.2.1)
  have hdP1 := abs_le.mp (hdiff_coord pP.2.1 q.1.2.1 hstP.2.2.1 hstP.2.2.2)
  have hdM0 := abs_le.mp (hdiff_coord pM.1.1 q.1.1.1 hstM.1 hstM.2.1)
  have hdM1 := abs_le.mp (hdiff_coord pM.2.1 q.1.2.1 hstM.2.2.1 hstM.2.2.2)
  rw [← hpq0] at hdP0 hdM0; rw [← hpq1] at hdP1 hdM1
  by_cases hx_lo : -1 < -L + (((pM.1.1 : ℤ) + 1 : ℤ) : ℝ) * h
  · by_cases hx_hi : -L + (((pM.1.1 : ℤ) + 1 : ℤ) : ℝ) * h < 1
    · by_cases hy_lo : -1 < -L + (((pM.2.1 : ℤ) + 1 : ℤ) : ℝ) * h
      · have hy_hi : 1 ≤ -L + (((pM.2.1 : ℤ) + 1 : ℤ) : ℝ) * h :=
          le_of_not_gt fun hlt ↦ hpM ⟨hx_lo, hx_hi, hy_lo, hlt⟩
        refine (closestSquareSide_signedDist_le pq 2).trans ?_
        rw [abs_extSideSignedDist_zero_one, abs_le]
        exact ⟨by linarith [hpP.2.2.2], by linarith [hpP.2.2.2]⟩
      · refine (closestSquareSide_signedDist_le pq 0).trans ?_
        rw [abs_extSideSignedDist_zero_one, abs_le]
        exact ⟨by linarith [hpP.2.2.1], by linarith [hpP.2.2.1]⟩
    · refine (closestSquareSide_signedDist_le pq 1).trans ?_
      rw [abs_extSideSignedDist_zero_one, abs_le]
      exact ⟨by linarith [hpP.2.1], by linarith [hpP.2.1]⟩
  · refine (closestSquareSide_signedDist_le pq 3).trans ?_
    rw [abs_extSideSignedDist_zero_one, abs_le]; exact ⟨by linarith [hpP.1], by linarith [hpP.1]⟩

private lemma convex_openRect (x₀ x₁ y₀ y₁ : ℝ) : Convex ℝ (openRect x₀ x₁ y₀ y₁) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_openRect, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hq
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · first
      | have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.1 ha_pos)
          (mul_le_mul_of_nonneg_left hq.1.le hb);
        linarith [show a * x₀ + b * x₀ = x₀ by linear_combination x₀ * hab]
      | have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2.1 ha_pos)
          (mul_le_mul_of_nonneg_left hq.2.1.le hb);
        linarith [show a * x₁ + b * x₁ = x₁ by linear_combination x₁ * hab]
      | have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2.2.1 ha_pos)
          (mul_le_mul_of_nonneg_left hq.2.2.1.le hb);
        linarith [show a * y₀ + b * y₀ = y₀ by linear_combination y₀ * hab]
      | have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2.2.2 ha_pos)
          (mul_le_mul_of_nonneg_left hq.2.2.2.le hb);
        linarith [show a * y₁ + b * y₁ = y₁ by linear_combination y₁ * hab]

private lemma extSideFootpoint_zero_one_mem_auxRect {L : ℝ} (hL : 1 < L) (s : Fin 4)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ auxRect L) :
    extSideFootpoint 0 1 s p ∈ auxRect L := by
  rw [auxRect_def, mem_openRect] at hp ⊢
  fin_cases s
  · rw [extSideFootpoint_def, extSideOrigin_def, extSideTangentParam_def, extSideNormal_def,
      extSideTangent_def, e₁_def, e₂_def, EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul, sub_zero, zero_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith, by linarith⟩
  · rw [extSideFootpoint_def, extSideOrigin_def, extSideTangentParam_def, extSideNormal_def,
      extSideTangent_def, e₁_def, e₂_def, EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul, sub_zero, zero_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, add_zero]
    exact ⟨by linarith, by linarith, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  · rw [extSideFootpoint_def, extSideOrigin_def, extSideTangentParam_def, extSideNormal_def,
      extSideTangent_def, e₁_def, e₂_def, EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul, sub_zero, zero_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, add_zero]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith, by linarith⟩
  · rw [extSideFootpoint_def, extSideOrigin_def, extSideTangentParam_def, extSideNormal_def,
      extSideTangent_def, e₁_def, e₂_def, EuclideanSpace.inner_single_right]
    simp only [Fin.isValue, RCLike.conj_to_real, one_mul, sub_zero, zero_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    exact ⟨by linarith, by linarith, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- **Concrete End-to-End $\mathcal{O}(h^4)$ Convergence on `paperBaseGridSets (11 / 10) N`**:
for any wavenumber `k ≠ 0`, any `C⁶` solution `u` of `helmholtzPdeOp (k : ℂ) u = 0` on
`auxRect (11 / 10) = (-1.1, 1.1)²` with `‖D⁶ u‖ ≤ M₆` (`0 ≤ M₆`), and every grid resolution
`N ≥ 64` (`h = 2 * (11 / 10) / (N + 1)`), at every node `q ∈ (paperBaseGridSets (11 / 10) N).Nplus`,
the six-term Reznik difference potential approximates `sampleGrid (-11 / 10) (-11 / 10) h u q` to
fourth order `O(h ^ 4)`. -/
theorem reznik_diffPotential_paperBaseGridSets_fourth_order {k M₆ : ℝ} (hk : k ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 6 u)
    (hpde : ∀ p ∈ auxRect (11 / 10), helmholtzPdeOp (k : ℂ) u p = 0)
    (hM₆_nn : 0 ≤ M₆) (hM₆ : ∀ p ∈ auxRect (11 / 10), ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆)
    {N : ℕ} (hN : 64 ≤ N)
    {q : Fin (N + 2) × Fin (N + 2)} (hq : q ∈ (paperBaseGridSets (11 / 10) N).Nplus) :
    let h := 2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)
    let hh : 0 < h := by positivity
    ‖diffPotential (paperBaseGridSets (11 / 10) N) h k hh hk
        (extOpHom6 (k : ℂ) 0 1 (baseAuxNodeCoord (11 / 10) h)
          (fun r ↦ closestSquareSide (baseAuxNodeCoord (11 / 10) h r))
          (paperBaseGridSets (11 / 10) N).gamma (squareCauchyTrace 0 1 u)) q -
      sampleGrid (-11 / 10) (-11 / 10) h u q‖ ≤
      reznikErrorConst (11 / 10) (11 / 10) k (M₆ / 720) ((23 / 180) * M₆) * h ^ 4 := by
  intro h hh
  have hN_pos : 0 < (N : ℝ) + 1 := by positivity
  have hh_lt : h < 1 / 10 := by
    dsimp only [h]; rw [div_lt_iff₀ hN_pos]
    have : (64 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hNh : 2 * (11 / 10 : ℝ) = ((N : ℝ) + 1) * h :=
    (mul_div_cancel₀ (2 * (11 / 10 : ℝ)) hN_pos.ne').symm
  have hcell : ∀ r ∈ (paperBaseGridSets (11 / 10) N).Mplus, ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0 - (-(11 / 10 : ℝ) + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h →
        |x 1 - (-(11 / 10 : ℝ) + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h →
          x ∈ auxRect (11 / 10) := by
    intro r hr x hx0 hx1
    rw [mem_paperBaseGridSets_Mplus, baseSquare_def, mem_openRect,
      gridPoint2D_zero, gridPoint2D_one] at hr
    change -1 < -(11 / 10 : ℝ) + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h ∧
      -(11 / 10 : ℝ) + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h < 1 ∧
      -1 < -(11 / 10 : ℝ) + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h ∧
      -(11 / 10 : ℝ) + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h < 1 at hr
    rw [auxRect_def, mem_openRect]
    obtain ⟨hx0_l, hx0_u⟩ := abs_le.mp hx0; obtain ⟨hx1_l, hx1_u⟩ := abs_le.mp hx1
    exact ⟨by linarith [hr.1, hh_lt], by linarith [hr.2.1, hh_lt],
      by linarith [hr.2.2.1, hh_lt], by linarith [hr.2.2.2, hh_lt]⟩
  have hγ_mem : ∀ r : ↥(paperBaseGridSets (11 / 10) N).gamma,
      extSideFootpoint 0 1 (closestSquareSide (baseAuxNodeCoord (11 / 10) h r.1))
          (baseAuxNodeCoord (11 / 10) h r.1) ∈ auxRect (11 / 10) ∧
        baseAuxNodeCoord (11 / 10) h r.1 ∈ auxRect (11 / 10) := fun r ↦ by
    obtain ⟨p, hp, hst⟩ := ((paperBaseGridSets (11 / 10) N).mem_Nplus r.1).mp
      ((paperBaseGridSets (11 / 10) N).gamma_subset_Nplus r.2)
    rw [inStencil3x3_iff] at hst
    have hnode : baseAuxNodeCoord (11 / 10) h r.1 ∈ auxRect (11 / 10) := by
      refine hcell p hp _ ?_ ?_
      · rw [baseAuxNodeCoord_def, gridPoint2D_zero]; push_cast
        rw [show -(11 / 10 : ℝ) + (r.1.1.1 : ℝ) * h - (-(11 / 10 : ℝ) + ((p.1.1 : ℝ) + 1) * h) =
          ((r.1.1.1 : ℝ) - ((p.1.1 : ℝ) + 1)) * h by ring, abs_mul, abs_of_pos hh]
        exact mul_le_of_le_one_left hh.le (nat_coord_sub_succ_abs_le hst.1 hst.2.1)
      · rw [baseAuxNodeCoord_def, gridPoint2D_one]; push_cast
        rw [show -(11 / 10 : ℝ) + (r.1.2.1 : ℝ) * h - (-(11 / 10 : ℝ) + ((p.2.1 : ℝ) + 1) * h) =
          ((r.1.2.1 : ℝ) - ((p.2.1 : ℝ) + 1)) * h by ring, abs_mul, abs_of_pos hh]
        exact mul_le_of_le_one_left hh.le (nat_coord_sub_succ_abs_le hst.2.2.1 hst.2.2.2)
    exact ⟨extSideFootpoint_zero_one_mem_auxRect (by norm_num) _ hnode, hnode⟩
  have hγ_dist : ∀ r : ↥(paperBaseGridSets (11 / 10) N).gamma,
      |extSideSignedDist 0 1 (closestSquareSide (baseAuxNodeCoord (11 / 10) h r.1))
        (baseAuxNodeCoord (11 / 10) h r.1)| ≤ 1 * h := fun r ↦ by
    rw [one_mul]; exact paperBaseGridSets_gamma_signedDist_le (by norm_num) N r
  have hcoord : ∀ r : Fin (N + 2) × Fin (N + 2),
      baseAuxNodeCoord (11 / 10) h r = gridPoint2D (-(11 / 10)) (-(11 / 10)) h r.1.1 r.2.1 :=
    fun r ↦ baseAuxNodeCoord_def (11 / 10) h r
  have hb := reznik_diffPotential_fourth_order_bound (isCollaredGridSet_paperBaseGridSets hN)
    (Lx := 11 / 10) (Ly := 11 / 10) (x₀ := -(11 / 10)) (y₀ := -(11 / 10)) (M₆ := M₆) (C_γ := 1)
    (by norm_num) (by norm_num) hh (by linarith) hk hNh.symm.le hNh 0 1
    (fun r ↦ closestSquareSide (baseAuxNodeCoord (11 / 10) h r)) hu
    (by rw [auxRect_def]; exact isOpen_openRect _ _ _ _)
    (by rw [auxRect_def]; exact convex_openRect _ _ _ _)
    hpde hM₆_nn hM₆ hcell
    (fun r ↦ by simpa only [← hcoord r.1] using hγ_mem r)
    (fun r ↦ by simpa only [← hcoord r.1] using hγ_dist r) hq
  dsimp only at hb
  have hcoord_eq : (fun r : Fin (N + 2) × Fin (N + 2) ↦
      gridPoint2D (-(11 / 10 : ℝ)) (-(11 / 10 : ℝ)) h r.1.1 r.2.1) =
      baseAuxNodeCoord (11 / 10) h := funext fun r ↦ (hcoord r).symm
  rw [hcoord_eq, one_pow, mul_one] at hb
  rwa [show (-11 / 10 : ℝ) = -(11 / 10 : ℝ) by norm_num]

/-- **Grid-Uniform $\mathcal{O}(h^4)$ Convergence on `paperBaseGridSets (11 / 10) N`**: for any
`k ≠ 0` and any `C⁶` solution `u` of `helmholtzPdeOp (k : ℂ) u = 0` on `auxRect (11 / 10)`, there
exists a positive constant `C > 0` independent of `N` such that the six-term Reznik difference
potential error is bounded by `C * h ^ 4` across all `N ≥ 64` and all `q ∈ Nplus`. -/
theorem reznik_diffPotential_paperBaseGridSets_fourth_order_uniform {k : ℝ} (hk : k ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 6 u)
    (hpde : ∀ p ∈ auxRect (11 / 10), helmholtzPdeOp (k : ℂ) u p = 0) :
    ∃ C > 0, ∀ ⦃N : ℕ⦄, 64 ≤ N →
      ∀ q ∈ (paperBaseGridSets (11 / 10) N).Nplus,
        let h := 2 * (11 / 10 : ℝ) / ((N : ℝ) + 1)
        let hh : 0 < h := by positivity
        ‖diffPotential (paperBaseGridSets (11 / 10) N) h k hh hk
            (extOpHom6 (k : ℂ) 0 1 (baseAuxNodeCoord (11 / 10) h)
              (fun r ↦ closestSquareSide (baseAuxNodeCoord (11 / 10) h r))
              (paperBaseGridSets (11 / 10) N).gamma (squareCauchyTrace 0 1 u)) q -
          sampleGrid (-11 / 10) (-11 / 10) h u q‖ ≤ C * h ^ 4 := by
  have hcont : Continuous (fun p ↦ ‖iteratedFDeriv ℝ 6 u p‖) :=
    (hu.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (22 / 10)).exists_bound_of_continuousOn
      hcont.continuousOn
  let M₆ : ℝ := |M| + 1
  have hM₆_pos : 0 < M₆ := by dsimp only [M₆]; positivity
  have hM₆ : ∀ p ∈ auxRect (11 / 10), ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆ := fun p hp ↦ by
    rw [auxRect_def, mem_openRect] at hp
    have hball : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (22 / 10) := by
      rw [Metric.mem_closedBall, dist_zero_right, ← point2D_eta p, point2D_eq_smul_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_e₁, norm_e₂, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith [abs_le.mpr ⟨hp.1.le, hp.2.1.le⟩, abs_le.mpr ⟨hp.2.2.1.le, hp.2.2.2.le⟩]
    have hb := hM p hball; rw [Real.norm_eq_abs, abs_norm] at hb
    dsimp only [M₆]; linarith [le_abs_self M]
  let C := reznikErrorConst (11 / 10) (11 / 10) k (M₆ / 720) ((23 / 180) * M₆)
  have hC_pos : 0 < C := by
    dsimp only [C]; rw [reznikErrorConst_def]
    have := auxGreenStabilityConst_pos (Lx := 11 / 10) (Ly := 11 / 10)
      (by norm_num) (by norm_num) hk
    positivity
  exact ⟨C, hC_pos, fun N hN q hq ↦
    reznik_diffPotential_paperBaseGridSets_fourth_order hk hu hpde hM₆_pos.le hM₆ hN hq⟩

/-! ### 3. Five-Term `extOp`: $\mathcal{O}(h^3)$ and Boundary-Layer $\mathcal{O}(h^4)$ -/

/-- **Unconditional $\mathcal{O}(h^3)$ Convergence for the Five-Term Extension `extOp`**: for any
`C⁶` inhomogeneous Helmholtz solution `helmholtzPdeOp (k : ℂ) u = f` on an open convex domain `U`,
the five-term Taylor extension `extOp` (`O(h ^ 5)` on `G.gamma`) yields unconditional `O(h ^ 3)`
convergence on `G.Nplus` via Reznik's general `p = 3` (`p + 2 = 5`) estimate. -/
theorem reznik_extOp_third_order_bound {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {Lx Ly x₀ y₀ h k M₅ M₆ C_γ : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4)
    {u f : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 6 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpde : ∀ p ∈ U, helmholtzPdeOp (k : ℂ) u p = f p)
    (hM₅_nn : 0 ≤ M₅) (hM₆_nn : 0 ≤ M₆) (hCγ_nn : 0 ≤ C_γ)
    (hM₅ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 5 u p‖ ≤ M₅)
    (hM₆ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆)
    (hcell_U : ∀ r ∈ G.Mplus, ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0 - (x₀ + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h →
        |x 1 - (y₀ + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h → x ∈ U)
    (hγ_mem : ∀ r : ↥G.gamma,
      extSideFootpoint center halfSide (sideIdx r.1) (gridPoint2D x₀ y₀ h r.1.1.1 r.1.2.1) ∈ U ∧
        gridPoint2D x₀ y₀ h r.1.1.1 r.1.2.1 ∈ U)
    (hγ_dist : ∀ r : ↥G.gamma,
      |extSideSignedDist center halfSide (sideIdx r.1)
        (gridPoint2D x₀ y₀ h r.1.1.1 r.1.2.1)| ≤ C_γ * h)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    let nodeCoord := fun r : Fin (M + 2) × Fin (N + 2) ↦ gridPoint2D x₀ y₀ h r.1.1 r.2.1
    let g := compactHelmholtzRHS (sampleGrid (P := M + 2) (Q := N + 2) x₀ y₀ h f)
    ‖(diffPotential G h k hh hk
          (extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
            (squareCauchyTrace center halfSide u) f) q +
        auxGreenOp M N h k hh hk (truncInt G.Mplus g) q) -
      sampleGrid x₀ y₀ h u q‖ ≤
      reznikErrorConst Lx Ly k (M₅ * C_γ ^ 5 / 120) ((23 / 180) * M₆) * h ^ 3 := by
  intro nodeCoord g
  have h_ext : ∀ r : ↥G.gamma,
      ‖extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
          (squareCauchyTrace center halfSide u) f r - sampleGrid x₀ y₀ h u r.1‖ ≤
        (M₅ * C_γ ^ 5 / 120) * h ^ (3 + 2) := fun r ↦ by
    rw [sampleGrid_apply]
    exact extOp_error_bound_of_dist_le (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
      (hu.of_le (by norm_num)) hU_open hU_conv hpde hM₅_nn hCγ_nn hh.le hM₅ hγ_mem hγ_dist r
  have h_int : ∀ r ∈ G.Mplus,
      ‖compactHelmholtzLHS h (k : ℂ) (sampleGrid x₀ y₀ h u) r - g r‖ ≤
        ((23 / 180) * M₆) * h ^ 3 := fun r hr ↦
    (interior_compact_residual_le (G := G) hh hu hpde hM₆ hcell_U hr).trans
      (mul_le_mul_of_nonneg_left
        (by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one]
            exact mul_le_of_le_one_right (by positivity) hh1) (by positivity))
  exact reznik_error_bound_of_order hG 3 hLx hLy hh hh1 hk hM hN
    (by positivity) (by positivity) (sampleGrid x₀ y₀ h u) g _ h_ext h_int hq

/-- **Boundary-Layer-Improved $\mathcal{O}(h^4)$ Theorem for the Five-Term Extension `extOp`
(`EvanNorth-elsevier.tex`, line 627)**: whenever the boundary-layer difference potential of the
`O(h ^ 5)` extension residual `extOp ... - traceGamma G.gamma (sampleGrid ... u)` satisfies the
observed normal-difference cancellation bound `C_bl * h ^ 4` at `q ∈ G.Nplus`, the five-term
extension `extOp` achieves full fourth-order `O(h ^ 4)` convergence without a sixth Taylor term. -/
theorem reznik_extOp_fourth_order_of_boundary_layer {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {Lx Ly x₀ y₀ h k M₆ C_bl : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4)
    {u f : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 6 u)
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hpde : ∀ p ∈ U, helmholtzPdeOp (k : ℂ) u p = f p)
    (hM₆_nn : 0 ≤ M₆) (hM₆ : ∀ p ∈ U, ‖iteratedFDeriv ℝ 6 u p‖ ≤ M₆)
    (hcell_U : ∀ r ∈ G.Mplus, ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0 - (x₀ + (((r.1.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h →
        |x 1 - (y₀ + (((r.2.1 : ℤ) + 1 : ℤ) : ℝ) * h)| ≤ h → x ∈ U)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus)
    (hbl : ‖diffPotential G h k hh hk
        (extOp (k : ℂ) center halfSide
            (fun r ↦ gridPoint2D x₀ y₀ h r.1.1 r.2.1) sideIdx G.gamma
            (squareCauchyTrace center halfSide u) f -
          traceGamma G.gamma (sampleGrid x₀ y₀ h u)) q‖ ≤ C_bl * h ^ 4) :
    let nodeCoord := fun r : Fin (M + 2) × Fin (N + 2) ↦ gridPoint2D x₀ y₀ h r.1.1 r.2.1
    let g := compactHelmholtzRHS (sampleGrid (P := M + 2) (Q := N + 2) x₀ y₀ h f)
    ‖(diffPotential G h k hh hk
          (extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
            (squareCauchyTrace center halfSide u) f) q +
        auxGreenOp M N h k hh hk (truncInt G.Mplus g) q) -
      sampleGrid x₀ y₀ h u q‖ ≤
      (C_bl + auxGreenStabilityConst Lx Ly k * ((23 / 180) * M₆)) * h ^ 4 := by
  intro nodeCoord g
  let u_grid := sampleGrid (P := M + 2) (Q := N + 2) x₀ y₀ h u
  let ξ := extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
    (squareCauchyTrace center halfSide u) f
  have herr_id := reznik_error_identity hG hh hk u_grid g ξ hq
  have hres_le : ∀ r : Fin M × Fin N,
      ‖truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid - g) r‖ ≤
        ((23 / 180) * M₆) * h ^ 4 := fun r ↦ by
    by_cases hr : r ∈ G.Mplus
    · rw [truncInt_of_mem _ _ hr, Pi.sub_apply]
      exact interior_compact_residual_le (G := G) hh hu hpde hM₆ hcell_U hr
    · rw [truncInt_of_notMem _ _ hr, norm_zero]; positivity
  have hgreen := auxGreenOp_norm_le hLx hLy hh hh1 hk hM hN (by positivity) hres_le q
  change ‖(diffPotential G h k hh hk ξ q + auxGreenOp M N h k hh hk (truncInt G.Mplus g) q) -
    u_grid q‖ ≤ _
  rw [herr_id]
  exact (norm_sub_le _ _).trans ((add_le_add hbl hgreen).trans_eq (by ring))

end Papers.arxiv_2103_12172
