module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. D. Cong, "Semigroup property of
   fractional differential operators and its applications", arXiv:2107.08914,
   https://arxiv.org/abs/2107.08914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08914.MultiTermReduction
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.FractionalCalculus.MatignonStability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Illustrative Examples for Multi-Term and Multi-Order Caputo Systems

Formalizes Section 5 (`\label{sec.examples}`) of N. D. Cong (`arXiv:2107.08914`):

1. **Example 18** (Eqs. (18)–(20)): the $3/2$-order equation
   ${}^C D_0^{3/2} x - {}^C D_0^1 x = 0$ on $[0, 2]$, explicit fundamental solutions `ex1_x0` and
   `ex1_x1` in $C^1([0, 2]) \setminus C^2([0, 2])$, reduction via
   `thm_reduce_forward`/`thm_reduce_backward` to the $3$-dimensional order-$1/2$ linear system
   with matrix `ex1_A`, Formalization Notes counterexamples (`ex1_x1_deriv_counterexample`,
   `ex1_x1_iteratedDeriv_two_counterexample`, `ex1_y_hat_2_counterexample`), and repaired
   identities and fundamental vectors `ex1_yhat1`, `ex1_yhat2`.
2. **Example 19** (Eqs. (21)–(22)): the $2$-dimensional multi-order Caputo
   system of orders $(1/2, 1/4)$ with matrix `ex2_A`, equivalence with the $3$-dimensional
   order-$1/4$ system with matrix `ex2_AStar`, exact characteristic polynomial `ex2_charpoly`,
   Matignon stability `ex2_isMatignonStable`, asymptotic decay `ex2_asymptotic_decay` as
   $t \to \infty$, and non-$C^1$ regularity of nonzero solutions.
-/

public section

namespace Papers.arxiv_2107_08914

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Matrix Real Topology

/-! ### 1. Shared Linear-System and Reduction Helpers -/

private lemma isMultiOrderCaputoSol_of_matrix_isCaputoLinearSol {k : ℕ}
    {μ a b : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hab : a < b) {M : Matrix (Fin k) (Fin k) ℝ}
    {y : ℝ → Fin k → ℝ} (hy : M.IsCaputoLinearSol μ a y) :
    IsMultiOrderCaputoSol (fun _ : Fin k ↦ μ) a b (fun _ v ↦ M *ᵥ v) (y a) y := by
  let _ := Classical.propDecidable
  have hF_cont : ContinuousOn (Function.uncurry fun (_ : ℝ) (v : Fin k → ℝ) ↦ M *ᵥ v)
      (Icc a b ×ˢ univ) :=
    (M.mulVecLin.continuous_of_finiteDimensional.comp continuous_snd).continuousOn
  refine (isMultiOrderCaputoSol_iff_volterra (fun _ ↦ ⟨hμ0, hμ1.le⟩) hab hF_cont).mpr
    ⟨hy.1.mono Icc_subset_Ici_self, fun t ht i ↦ ?_⟩
  have hvol := hy.eq_add_riemannLiouvilleIntegral hμ0 hμ1 ht.1
  have hint : RiemannLiouvilleIntegrable μ a (fun s ↦ M *ᵥ y s) t :=
    ContinuousOn.riemannLiouvilleIntegrable hμ0
      (M.mulVecLin.continuous_of_finiteDimensional.continuousOn.comp
        (hy.1.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ)
    i).comp_riemannLiouvilleIntegral hint
  rw [ContinuousLinearMap.proj_apply] at hproj
  have hcoord : y t i = y a i + riemannLiouvilleIntegral μ a (fun s ↦ M *ᵥ y s) t i :=
    congrFun hvol i
  rw [hproj, ← rlIntegral_of_pos hμ0] at hcoord
  exact hcoord

private lemma isMultiTermCaputoSol_congr {k : ℕ} {hk : 1 ≤ k} {α : Fin k → ℝ} {a b : ℝ}
    (hab : a < b) {f : ℝ → (Fin k → ℝ) → ℝ} {x₀ : ℕ → ℝ} {x y : ℝ → ℝ}
    (hxy : EqOn x y (Icc a b)) (hx : IsMultiTermCaputoSol hk α a b f x₀ x) :
    IsMultiTermCaputoSol hk α a b f x₀ y := by
  refine isMultiTermCaputoSol_iff.mpr ⟨hx.isContCaputoDiffOn.congr hab hxy, fun j hj ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [← iteratedDerivWithin_congr hxy ⟨le_rfl, hab.le⟩]; exact hx.iteratedDerivWithin_eq hj
  · rw [caputoDerivWithin_congr hab ht hxy.symm, hx.caputoDerivWithin_eq ht]
    congr 1; ext i; by_cases hi : i.1 = 0
    · simp [hi, hxy ht]
    · simp [hi, caputoDerivWithin_congr hab ht hxy]

/-! ### 2. Example 18: Fundamental Solutions and Formalization Notes (`eqn.ex1`–`eqn.ex3`) -/

/-- First fundamental solution $x_0(t) = 1$ to Example 1 (`\label{eqn.ex1}`). -/
def ex1_x0 (_t : ℝ) : ℝ := 1

/-- Definitional unfolding of `ex1_x0`. -/
lemma ex1_x0_def : ex1_x0 = fun _ : ℝ ↦ (1 : ℝ) := by rfl

/-- Pointwise evaluation lemma for `ex1_x0`. -/
@[simp, grind =] theorem ex1_x0_apply (t : ℝ) : ex1_x0 t = 1 := by rfl

/-- Mittag-Leffler representation $E_{1/2}(t^{1/2}) - t^{1/2} E_{1/2, 3/2}(t^{1/2}) = 1 = x_0(t)$.
-/
theorem ex1_x0_eq_mittagLeffler (t : ℝ) :
    Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)) -
      t ^ (1 / 2 : ℝ) * Real.mittagLeffler (1 / 2) (1 / 2 + 1) (t ^ (1 / 2 : ℝ)) =
      ex1_x0 t := by
  have h := Real.mul_mittagLeffler_add_left (by norm_num : (0 : ℝ) < 1 / 2) 1 (t ^ (1 / 2 : ℝ))
  rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at h
  rw [ex1_x0_apply, h]; ring

/-- Second fundamental solution $x_1(t) = t E_{1/2, 2}(t^{1/2})$ to Example 1
(`\label{eqn.ex1}`). -/
noncomputable def ex1_x1 (t : ℝ) : ℝ :=
  t * Real.mittagLeffler (1 / 2) 2 (t ^ (1 / 2 : ℝ))

/-- Definitional unfolding of `ex1_x1`. -/
lemma ex1_x1_def :
    ex1_x1 = fun t : ℝ ↦ t * Real.mittagLeffler (1 / 2) 2 (t ^ (1 / 2 : ℝ)) := by rfl

/-- Pointwise evaluation lemma for `ex1_x1`. -/
@[simp, grind =] theorem ex1_x1_apply (t : ℝ) :
    ex1_x1 t = t * Real.mittagLeffler (1 / 2) 2 (t ^ (1 / 2 : ℝ)) := by rfl

private lemma hasDerivAt_ex1_x1_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt ex1_x1 (Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ))) t := by
  have hd := Real.hasDerivAt_rpow_mul_prabhakar (by norm_num : (0 : ℝ) < 1 / 2) 2 1 1 ht
  have heq : ex1_x1 =ᶠ[𝓝 t]
      fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * Real.prabhakar (1 / 2) 2 1 (1 * s ^ (1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s _
    simp [ex1_x1_apply, Real.rpow_one, Real.prabhakar_one_gamma, show (2 : ℝ) - 1 = 1 by norm_num]
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  norm_num [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- First-derivative regularity and formula on $[0, 2]$ for `ex1_x1`:
$x_1 \in C^1([0, 2])$ and $D x_1(t) = E_{1/2}(t^{1/2})$ for all $t \in [0, 2]$ (repairing the
spurious term in `main.tex:825`). -/
theorem ex1_x1_deriv :
    ContDiffOn ℝ 1 ex1_x1 (Icc 0 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 2,
        derivWithin ex1_x1 (Icc 0 2) t = Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)) := by
  have hunique := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  have hhas : ∀ t ∈ Icc (0 : ℝ) 2,
      HasDerivWithinAt ex1_x1 (Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ))) (Icc 0 2) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Real.zero_rpow (by norm_num), Real.mittagLefflerOne_zero,
        hasDerivWithinAt_iff_tendsto_slope]
      have hcont : Continuous fun s : ℝ ↦ Real.mittagLeffler (1 / 2) 2 (s ^ (1 / 2 : ℝ)) :=
        (Real.contDiff_mittagLeffler (by norm_num) 2).continuous.comp
          (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
      refine ((by simpa [hG2] using hcont.tendsto 0 :
          Tendsto (fun s : ℝ ↦ Real.mittagLeffler (1 / 2) 2 (s ^ (1 / 2 : ℝ)))
            (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_ne : s ≠ 0 := hs.2
      rw [slope_def_field, ex1_x1_apply, ex1_x1_apply, zero_mul, sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hs_ne]
    · exact (hasDerivAt_ex1_x1_of_pos ht_pos).hasDerivWithinAt
  have hder : ∀ t ∈ Icc (0 : ℝ) 2,
      derivWithin ex1_x1 (Icc 0 2) t = Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)) :=
    fun t ht ↦ (hhas t ht).derivWithin (hunique.uniqueDiffWithinAt ht)
  have hcont_d : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)))
      (Icc 0 2) :=
    (Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  refine ⟨(contDiffOn_one_iff_derivWithin hunique).mpr
    ⟨fun t ht ↦ (hhas t ht).differentiableWithinAt, hcont_d.congr hder⟩, hder⟩

/-- Counterexample for literal `main.tex:825` (Example 18):
$D x_1(1) \ne E_{1/2}(1) + E_{1/2, 1/2}(1)$. -/
theorem ex1_x1_deriv_counterexample :
    derivWithin ex1_x1 (Icc 0 2) 1 ≠
      Real.mittagLefflerOne (1 / 2) ((1 : ℝ) ^ (1 / 2 : ℝ)) +
        Real.mittagLeffler (1 / 2) (1 / 2) ((1 : ℝ) ^ (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [ex1_x1_deriv.2 1 ⟨zero_le_one, by norm_num⟩, Real.one_rpow, mul_one]
  have hpos : 0 < Real.mittagLeffler (1 / 2) (1 / 2) 1 :=
    Real.mittagLeffler_pos (by norm_num) (by norm_num) zero_le_one
  linarith

/-- Second derivative on $(0, 2]$ and failure of $C^2([0, 2])$ regularity for `ex1_x1`:
$x_1 \in C^1([0, 2]) \cap C^2((0, 2])$ with $D^2 x_1(t) = t^{-1/2} E_{1/2, 1/2}(t^{1/2})$,
and $x_1 \notin C^2([0, 2])$. -/
theorem ex1_x1_iteratedDeriv_two :
    ContDiffOn ℝ 2 ex1_x1 (Ioc 0 2) ∧
      (∀ t ∈ Ioc (0 : ℝ) 2,
        iteratedDerivWithin 2 ex1_x1 (Ioc 0 2) t =
          t ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2) (t ^ (1 / 2 : ℝ))) ∧
      (∀ t ∈ Ioc (0 : ℝ) 2,
        iteratedDeriv 2 ex1_x1 t =
          t ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2) (t ^ (1 / 2 : ℝ))) ∧
      ¬ ContDiffOn ℝ 2 ex1_x1 (Icc 0 2) := by
  have hcd_at : ∀ t : ℝ, 0 < t → ContDiffAt ℝ ∞ ex1_x1 t := fun t ht ↦ by
    have hrpow : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) t := by
      simpa only [sub_zero] using
        (contDiffAt_sub_rpow (n := ∞) (a := (0 : ℝ)) (γ := (1 / 2 : ℝ)) ht)
    have hml : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Real.mittagLeffler (1 / 2) 2 (s ^ (1 / 2 : ℝ))) t :=
      (Real.contDiff_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 2).contDiffAt.comp t hrpow
    exact contDiffAt_id.mul hml
  have hder2 : ∀ t : ℝ, 0 < t →
      iteratedDeriv 2 ex1_x1 t =
        t ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2) (t ^ (1 / 2 : ℝ)) := by
    intro t ht
    have hd1 : deriv ex1_x1 =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.mittagLefflerOne (1 / 2) (1 * s ^ (1 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [one_mul, (hasDerivAt_ex1_x1_of_pos hs).deriv]
    have hd2 := Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2) 1 ht
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, hd2.deriv, one_mul, one_mul,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hnotc2 : ¬ ContDiffOn ℝ 2 ex1_x1 (Icc 0 2) := fun hcd2 ↦ by
    have hcont2 := hcd2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by norm_num))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
    have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hG_inv_pos : 0 < (Real.Gamma (1 / 2))⁻¹ := inv_pos.mpr hG_pos
    let K : ℝ := max (M * Real.Gamma (1 / 2)) 0 + 1
    have hK : 0 < K := by positivity
    let t : ℝ := min 1 (K ^ (-2 : ℝ))
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos hK _)
    have ht_lt : t < 2 := (min_le_left 1 _).trans_lt (by norm_num)
    have ht_oo : t ∈ Ioo (0 : ℝ) 2 := ⟨ht_pos, ht_lt⟩
    have hnorm : ‖iteratedDerivWithin 2 ex1_x1 (Icc 0 2) t‖ ≤ M := hM t (Ioo_subset_Icc_self ht_oo)
    have heq_it : iteratedDerivWithin 2 ex1_x1 (Icc 0 2) t = iteratedDeriv 2 ex1_x1 t :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hcd2.contDiffAt (Icc_mem_nhds ht_oo.1 ht_oo.2)) (Ioo_subset_Icc_self ht_oo)
    have hml_lb :
        (Real.Gamma (1 / 2))⁻¹ ≤ Real.mittagLeffler (1 / 2) (1 / 2) (t ^ (1 / 2 : ℝ)) := by
      have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)
        (t ^ (1 / 2 : ℝ))
      have h0 := le_hasSum hsum 0 fun n _ ↦ div_nonneg
        (pow_nonneg (Real.rpow_nonneg ht_pos.le _) n)
        (Real.Gamma_pos_of_pos (by positivity)).le
      simpa [one_div] using h0
    rw [heq_it, hder2 t ht_pos, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
      abs_of_pos (Real.mittagLeffler_pos (by norm_num) (by norm_num)
        (Real.rpow_nonneg ht_pos.le _))]
      at hnorm
    have hK_le : K ≤ t ^ (-(1 / 2 : ℝ)) := by
      have hpow := Real.rpow_le_rpow_of_nonpos ht_pos (min_le_right 1 _)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rwa [← Real.rpow_mul hK.le, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hpow
    have hbig : K / Real.Gamma (1 / 2) ≤ M := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hK_le hml_lb hG_inv_pos.le (Real.rpow_nonneg ht_pos.le _)).trans hnorm
    have hK_le' : K ≤ M * Real.Gamma (1 / 2) := (div_le_iff₀ hG_pos).mp hbig
    linarith [le_max_left (M * Real.Gamma (1 / 2)) 0]
  refine ⟨fun t ht ↦ ((hcd_at t ht.1).of_le (by simp)).contDiffWithinAt, fun t ht ↦ ?_,
    fun t ht ↦ hder2 t ht.1, hnotc2⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 2)
    ((hcd_at t ht.1).of_le (by simp)) ht, hder2 t ht.1]

/-- Counterexample for literal `main.tex:827-829` at $t = 1$ (Example 18):
$D^2 x_1(1) \ne E_{1/2, 1/2}(1) \cdot 1^{1/2} + (D E_{1/2, 1/2}(s^{1/2}))(1) \cdot 1^{1/2} +
E_{1/2, 1/2}(1) \cdot \frac{1}{2} \cdot 1^{-1/2}$. -/
theorem ex1_x1_iteratedDeriv_two_counterexample :
    iteratedDeriv 2 ex1_x1 1 ≠
      Real.mittagLeffler (1 / 2) (1 / 2) ((1 : ℝ) ^ (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) +
        deriv (fun s : ℝ ↦ Real.mittagLeffler (1 / 2) (1 / 2) (s ^ (1 / 2 : ℝ))) 1 *
          (1 : ℝ) ^ (1 / 2 : ℝ) +
        Real.mittagLeffler (1 / 2) (1 / 2) ((1 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) *
          (1 : ℝ) ^ (1 / 2 - 1 : ℝ) := by
  rw [ex1_x1_iteratedDeriv_two.2.2.1 1 ⟨zero_lt_one, by norm_num⟩]
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 - 1 : ℝ)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hml_deriv := (Real.hasDerivAt_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)
    ((1 : ℝ) ^ (1 / 2 : ℝ))).comp 1 hrpow
  have hder_eq := hml_deriv.deriv
  dsimp only [Function.comp_def] at hder_eq
  rw [hder_eq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  simp only [Real.one_rpow, one_mul, mul_one]
  have hpos1 : 0 < Real.mittagLeffler (1 / 2) (1 / 2) 1 :=
    Real.mittagLeffler_pos (by norm_num) (by norm_num) zero_le_one
  have hpos2 : 0 < Real.prabhakar (1 / 2) 1 2 1 :=
    Real.prabhakar_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one
  linarith

/-- General series identity splitting the first two terms of `Real.mittagLefflerOne γ x`. -/
theorem mittagLefflerOne_sub_linear {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    -1 - x / Real.Gamma (1 + γ) + Real.mittagLefflerOne γ x =
      x ^ 2 * Real.mittagLeffler γ (2 * γ + 1) x := by
  have hsum := Real.hasSum_mittagLeffler hγ 1 x
  rw [← hasSum_nat_add_iff' 2] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.cast_zero, mul_zero, Real.Gamma_one, div_one, pow_one, Nat.cast_one, mul_one,
    add_comm γ 1] at hsum
  have hmul : HasSum (fun n : ℕ ↦ x ^ 2 * (x ^ n / Real.Gamma (γ * n + (2 * γ + 1))))
      (x ^ 2 * Real.mittagLeffler γ (2 * γ + 1) x) :=
    (Real.hasSum_mittagLeffler hγ (2 * γ + 1) x).mul_left (x ^ 2)
  have hcongr : (fun n : ℕ ↦ x ^ (n + 2) / Real.Gamma (γ * ((n + 2 : ℕ) : ℝ) + 1)) =
      fun n : ℕ ↦ x ^ 2 * (x ^ n / Real.Gamma (γ * n + (2 * γ + 1))) := by
    ext n
    rw [pow_add, mul_comm (x ^ n) (x ^ 2), mul_div_assoc,
      show γ * ((n + 2 : ℕ) : ℝ) + 1 = γ * n + (2 * γ + 1) by push_cast; ring]
  rw [hcongr] at hsum
  rw [← Real.mittagLefflerOne_def] at hsum
  rw [← hsum.unique hmul]; ring

/-- Repaired identity for `main.tex:891` (Example 18): for all $t \ge 0$,
$-1 - t^{1/2}/\Gamma(3/2) + E_{1/2}(t^{1/2}) = t E_{1/2, 2}(t^{1/2})$. -/
theorem ex1_x1_mittagLeffler_identity {t : ℝ} (ht : 0 ≤ t) :
    -1 - t ^ (1 / 2 : ℝ) / Real.Gamma (1 + 1 / 2 : ℝ) +
      Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)) =
      t * Real.mittagLeffler (1 / 2) 2 (t ^ (1 / 2 : ℝ)) := by
  have hid := mittagLefflerOne_sub_linear (by norm_num : (0 : ℝ) < 1 / 2) (t ^ (1 / 2 : ℝ))
  have hsq : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  rw [hsq, show 2 * (1 / 2 : ℝ) + 1 = 2 by norm_num] at hid
  exact hid

/-- Counterexample for literal `main.tex:882, 891` at $t = 0$ (Example 18): omitting the factor
$\Gamma(3/2)^{-1}$ on $t^{1/2}$ (equivalently multiplying $E_{1/2}$ by $\Gamma(3/2)$) violates
the identity at $t = 0$. -/
theorem ex1_y_hat_2_counterexample :
    -1 - (0 : ℝ) ^ (1 / 2 : ℝ) +
      Real.Gamma (1 + 1 / 2) * Real.mittagLefflerOne (1 / 2) ((0 : ℝ) ^ (1 / 2 : ℝ)) ≠
      0 * Real.mittagLeffler (1 / 2) 2 ((0 : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [Real.zero_rpow (by norm_num), Real.mittagLefflerOne_zero, sub_zero, mul_one, zero_mul]
  have hG : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hlt : Real.sqrt Real.pi < 2 := by
    have h4 : Real.sqrt Real.pi < Real.sqrt 4 := Real.sqrt_lt_sqrt Real.pi_nonneg Real.pi_lt_four
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h4
  linarith

/-- Companion matrix $A \in \mathbb{R}^{3 \times 3}$ for the reduced Example 1 system
(`\label{eqn.ex2}`). -/
def ex1_A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]

/-- Definitional unfolding of `ex1_A`. -/
lemma ex1_A_def : ex1_A = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] := by rfl

/-- Entrywise evaluation lemma for `ex1_A`. -/
@[simp, grind =] theorem ex1_A_apply (i j : Fin 3) :
    ex1_A i j = (![![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Characteristic polynomial of `ex1_A` (`\label{eqn.ex3}`): $\Delta_A(\lambda) = \lambda^3 -
\lambda^2$. -/
theorem ex1_charpoly : ex1_A.charpoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Fin.isValue]
  ring

/-- First fundamental vector solution $\hat{y}_1(t) = (1, 0, 0)^T$ to the reduced Example 1
system (`\label{eqn.ex2}`). -/
def ex1_yhat1 (_t : ℝ) : Fin 3 → ℝ := ![1, 0, 0]

/-- Definitional unfolding of `ex1_yhat1`. -/
lemma ex1_yhat1_def : ex1_yhat1 = fun _ : ℝ ↦ (![1, 0, 0] : Fin 3 → ℝ) := by rfl

/-- Pointwise evaluation lemma for `ex1_yhat1`. -/
@[simp, grind =] theorem ex1_yhat1_apply (t : ℝ) : ex1_yhat1 t = ![1, 0, 0] := by rfl

/-- Repaired second fundamental vector solution $\hat{y}_2(t)$ to the reduced Example 1 system
(`\label{eqn.ex2}`, repairing `main.tex:882`). -/
noncomputable def ex1_yhat2 (t : ℝ) : Fin 3 → ℝ :=
  ![-1 - t ^ (1 / 2 : ℝ) / Real.Gamma (1 + 1 / 2 : ℝ) +
      Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)),
    -1 + Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)),
    Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ))]

/-- Definitional unfolding of `ex1_yhat2`. -/
lemma ex1_yhat2_def :
    ex1_yhat2 = fun t : ℝ ↦
      ![-1 - t ^ (1 / 2 : ℝ) / Real.Gamma (1 + 1 / 2 : ℝ) +
          Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)),
        -1 + Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)),
        Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ))] := by rfl

/-- Pointwise evaluation lemma for `ex1_yhat2`. -/
@[simp, grind =] theorem ex1_yhat2_apply (t : ℝ) :
    ex1_yhat2 t =
      ![-1 - t ^ (1 / 2 : ℝ) / Real.Gamma (1 + 1 / 2 : ℝ) +
          Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)),
        -1 + Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)),
        Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ))] := by rfl

private lemma singleTermRHS_ex1 :
    singleTermRHS 2 (![1, 3 / 2] : Fin 2 → ℝ) (fun _ y ↦ y 1) =
      fun (_ : ℝ) (y : Fin 3 → ℝ) ↦ ex1_A *ᵥ y := by
  ext t y j
  rw [singleTermRHS_apply]
  fin_cases j
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma singleTermInit_ex1 (x₀ : ℕ → ℝ) :
    singleTermInit 3 2 x₀ = ![x₀ 0, 0, x₀ 1] := by
  ext j
  fin_cases j <;> simp [singleTermInit_apply]

/-- Equivalence between Example 1 (`\label{eqn.ex1}`) and its $3$-dimensional order-$1/2$
single-term reduction (`\label{eqn.ex2}`) on $[0, 2]$ via `thm_reduce_forward` and
`thm_reduce_backward`. -/
theorem ex1_reduction (x₀ : ℕ → ℝ) :
    (∀ X : ℝ → Fin 3 → ℝ,
      IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 2) 0 2 (fun _ y ↦ ex1_A *ᵥ y)
        ![x₀ 0, 0, x₀ 1] X →
      IsMultiTermCaputoSol (by decide : 1 ≤ 2) ![1, 3 / 2] 0 2 (fun _ y ↦ y 1) x₀
        (fun t ↦ X t 0)) ∧
    (∀ x : ℝ → ℝ,
      IsMultiTermCaputoSol (by decide : 1 ≤ 2) ![1, 3 / 2] 0 2 (fun _ y ↦ y 1) x₀ x →
      IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 2) 0 2 (fun _ y ↦ ex1_A *ᵥ y)
        ![x₀ 0, 0, x₀ 1]
        (fun t j ↦ caputoDerivWithin ((j.1 : ℝ) * (1 / 2)) 0 2 x t)) := by
  have hm : StrictMono (![1, 3 / 2] : Fin 2 → ℝ) :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  have hstep : ∀ (j : ℕ) (hj : j + 1 < 2),
      (![1, 3 / 2] : Fin 2 → ℝ) ⟨j + 1, hj⟩ -
        (![1, 3 / 2] : Fin 2 → ℝ) ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 1 := fun j hj ↦ by
    rcases (by omega : j = 0) with rfl; norm_num
  have hdiv : ∀ j : Fin 2, ∃ p : ℕ, (![1, 3 / 2] : Fin 2 → ℝ) j = (p : ℝ) / (2 : ℕ) := fun j ↦ by
    fin_cases j
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  have hN : ((3 : ℕ) : ℝ) = (2 : ℕ) * (![1, 3 / 2] : Fin 2 → ℝ) ⟨2 - 1, by decide⟩ := by norm_num
  have h12 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  refine ⟨fun X hX ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← singleTermRHS_ex1, ← singleTermInit_ex1 x₀, ← h12] at hX
    exact thm_reduce_forward (by decide : 1 ≤ 2) (by decide) (by norm_num) (by norm_num) hm hstep
      hdiv hN (by norm_num) hX
  · rw [← singleTermRHS_ex1, ← singleTermInit_ex1 x₀, ← h12]
    exact thm_reduce_backward (by decide : 1 ≤ 2) (by decide) (by norm_num) (by norm_num) hm hstep
      hdiv hN (by norm_num) hx

/-- Verification that `ex1_yhat1` solves the reduced order-$1/2$ Example 1 system on $[0, 2]$ with
initial value $(1, 0, 0)^T$. -/
theorem ex1_yhat1_solves :
    IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 2) 0 2 (fun _ y ↦ ex1_A *ᵥ y) ![1, 0, 0]
      ex1_yhat1 ∧
    ex1_yhat1 0 = ![1, 0, 0] := by
  have hv : LinearMap.toContinuousLinearMap ex1_A.mulVecLin (![1, 0, 0] : Fin 3 → ℝ) =
      (0 : ℝ) • ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hlin : ex1_A.IsCaputoLinearSol (1 / 2) 0
      (fun t ↦ Real.causalMittagLeffler (1 / 2) 0 0 t • (![1, 0, 0] : Fin 3 → ℝ)) :=
    ODE.isCaputoLinearSol_causalMittagLeffler_smul (by norm_num) (by norm_num) hv
  have hsol := isMultiOrderCaputoSol_of_matrix_isCaputoLinearSol (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 2) hlin
  have heq : (fun t ↦ Real.causalMittagLeffler (1 / 2) 0 0 t • (![1, 0, 0] : Fin 3 → ℝ)) =
      ex1_yhat1 := by
    ext t i
    simp [Real.causalMittagLeffler_def]
  rw [heq, Real.causalMittagLeffler_same (by norm_num), one_smul] at hsol
  exact ⟨hsol, by simp⟩

/-- Verification that the repaired vector `ex1_yhat2` solves the reduced order-$1/2$ Example 1
system on $[0, 2]$ with initial value $(0, 0, 1)^T$, has first coordinate matching `ex1_x1`,
and its first coordinate fails $C^2([0, 2])$ regularity. -/
theorem ex1_yhat2_solves :
    IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 2) 0 2 (fun _ y ↦ ex1_A *ᵥ y) ![0, 0, 1]
      ex1_yhat2 ∧
    ex1_yhat2 0 = ![0, 0, 1] ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ex1_yhat2 t 0 = ex1_x1 t) ∧
    ¬ ContDiffOn ℝ 2 (fun t ↦ ex1_yhat2 t 0) (Icc 0 2) := by
  let _ := Classical.propDecidable
  let v : Fin 3 → ℝ := ![1, 1, 1]
  let u : ℝ → Fin 3 → ℝ := fun t ↦ Real.causalMittagLeffler (1 / 2) 1 0 t • v
  let r : ℝ → Fin 3 → ℝ := fun t ↦ ![-1 - t ^ (1 / 2 : ℝ) / Real.Gamma (1 + 1 / 2 : ℝ), -1, 0]
  have hv : LinearMap.toContinuousLinearMap ex1_A.mulVecLin v = (1 : ℝ) • v := by
    ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hu_lin :
      ODE.IsCaputoLinearSol (1 / 2) 0 (LinearMap.toContinuousLinearMap ex1_A.mulVecLin) u :=
    ODE.isCaputoLinearSol_causalMittagLeffler_smul (by norm_num) (by norm_num) hv
  have hu_cont : ContinuousOn (fun s ↦ ex1_A *ᵥ u s) (Icc 0 2) :=
    (ex1_A.mulVecLin.continuous_of_finiteDimensional.continuousOn.comp
      (hu_lin.1.mono Icc_subset_Ici_self) fun _ _ ↦ mem_univ _)
  have hr_cont : ContinuousOn (fun s ↦ ex1_A *ᵥ r s) (Icc 0 2) := by
    have hconst : (fun s ↦ ex1_A *ᵥ r s) = fun _ ↦ ![-1, 0, 0] := by
      ext s i; fin_cases i <;> simp [r, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hconst]; exact continuousOn_const
  have hy_cont : ContinuousOn ex1_yhat2 (Icc 0 2) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hml : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)))
        (Icc 0 2) :=
      (Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp_continuousOn
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hrp : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Icc 0 2) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    fin_cases i <;> dsimp only
    · exact (((continuousOn_const (c := (-1 : ℝ))).sub
        (hrp.div_const (Real.Gamma (1 + 1 / 2 : ℝ)))).add hml).congr fun t _ ↦ by
        simp [ex1_yhat2_apply]
    · exact ((continuousOn_const (c := (-1 : ℝ))).add hml).congr fun t _ ↦ by
        simp [ex1_yhat2_apply]
    · exact hml.congr fun t _ ↦ by simp [ex1_yhat2_apply]
  have hsplit : ∀ t ∈ Icc (0 : ℝ) 2, ex1_yhat2 t = r t + u t := fun t ht ↦ by
    have hcm : Real.causalMittagLeffler (1 / 2) 1 0 t =
        Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)) := by
      rw [Real.causalMittagLeffler_of_ge ht.1, sub_zero, one_mul]
    have hu_t : u t = Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ)) • v := by
      dsimp only [u]; rw [hcm]
    ext i
    rw [ex1_yhat2_apply, Pi.add_apply, hu_t]
    fin_cases i <;> simp [r, v]
  have hF_cont : ContinuousOn (Function.uncurry fun (_ : ℝ) (y : Fin 3 → ℝ) ↦ ex1_A *ᵥ y)
      (Icc 0 2 ×ˢ univ) :=
    (ex1_A.mulVecLin.continuous_of_finiteDimensional.comp continuous_snd).continuousOn
  have hsol : IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 2) 0 2 (fun _ y ↦ ex1_A *ᵥ y)
      ![0, 0, 1] ex1_yhat2 := by
    refine (isMultiOrderCaputoSol_iff_volterra (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (by norm_num : (0 : ℝ) < 2) hF_cont).mpr ⟨hy_cont, fun t ht i ↦ ?_⟩
    have hu_vol : u t = ![1, 1, 1] +
        riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ ex1_A *ᵥ u s) t := by
      have hvol := hu_lin.eq_add_riemannLiouvilleIntegral (by norm_num) (by norm_num) ht.1
      have hu0 : u 0 = ![1, 1, 1] := by
        dsimp only [u, v]
        rw [Real.causalMittagLeffler_same (by norm_num), one_smul]
      simpa [hu0] using hvol
    have hr_vol : r t = ![-1, -1, 0] +
        riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ ex1_A *ᵥ r s) t := by
      have hAr : (fun s ↦ ex1_A *ᵥ r s) = fun _ ↦ (![-1, 0, 0] : Fin 3 → ℝ) := by
        ext s j; fin_cases j <;> simp [r, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hAr, riemannLiouvilleIntegral_const (by norm_num) ht.1,
        show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by norm_num]
      ext j; fin_cases j <;> simp [r, sub_zero]; ring
    have hsum_vol : ex1_yhat2 t = ![0, 0, 1] +
        riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ ex1_A *ᵥ ex1_yhat2 s) t := by
      have hrl_u := ContinuousOn.riemannLiouvilleIntegrable (α := 1 / 2) (a := 0) (x := t)
        (by norm_num) (hu_cont.mono (Icc_subset_Icc_right ht.2))
      have hrl_r := ContinuousOn.riemannLiouvilleIntegrable (α := 1 / 2) (a := 0) (x := t)
        (by norm_num) (hr_cont.mono (Icc_subset_Icc_right ht.2))
      have hadd := riemannLiouvilleIntegral_add hrl_r hrl_u
      have hcongr : riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ ex1_A *ᵥ ex1_yhat2 s) t =
          riemannLiouvilleIntegral (1 / 2) 0
            ((fun s ↦ ex1_A *ᵥ r s) + (fun s ↦ ex1_A *ᵥ u s)) t := by
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        rw [Pi.add_apply, ← Matrix.mulVec_add, ← hsplit s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      have hr_add : (![-1, -1, 0] : Fin 3 → ℝ) + ![1, 1, 1] = ![0, 0, 1] := by
        ext j; fin_cases j <;> norm_num
      rw [hsplit t ht, hr_vol, hu_vol, hcongr, hadd]
      ext j
      simp only [Pi.add_apply]
      have hj := congrFun hr_add j
      simp only [Pi.add_apply] at hj
      linear_combination hj
    have hint_y : RiemannLiouvilleIntegrable (1 / 2) 0 (fun s ↦ ex1_A *ᵥ ex1_yhat2 s) t :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
        (ex1_A.mulVecLin.continuous_of_finiteDimensional.continuousOn.comp
          (hy_cont.mono (Icc_subset_Icc_right ht.2)) fun _ _ ↦ mem_univ _)
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      i).comp_riemannLiouvilleIntegral hint_y
    rw [ContinuousLinearMap.proj_apply] at hproj
    have hcoord : ex1_yhat2 t i =
        ![0, 0, 1] i + riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ ex1_A *ᵥ ex1_yhat2 s) t i :=
      congrFun hsum_vol i
    rw [hproj, ← rlIntegral_of_pos (by norm_num)] at hcoord
    exact hcoord
  have hinit : ex1_yhat2 0 = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have hfirst : ∀ t ∈ Icc (0 : ℝ) 2, ex1_yhat2 t 0 = ex1_x1 t := fun t ht ↦ by
    rw [ex1_yhat2_apply, Matrix.cons_val_zero, ex1_x1_mittagLeffler_identity ht.1, ex1_x1_apply]
  have hnotc2 : ¬ ContDiffOn ℝ 2 (fun t ↦ ex1_yhat2 t 0) (Icc 0 2) := fun hcd ↦
    ex1_x1_iteratedDeriv_two.2.2.2 (hcd.congr fun t ht ↦ (hfirst t ht).symm)
  exact ⟨hsol, hinit, hfirst, hnotc2⟩

/-- Verification that `ex1_x0` solves Example 1 (`\label{eqn.ex1}`) on $[0, 2]$ with initial data
$(x_0(0), D x_0(0)) = (1, 0)$. -/
theorem ex1_x0_solves :
    IsMultiTermCaputoSol (by decide : 1 ≤ 2) ![1, 3 / 2] 0 2 (fun _ y ↦ y 1)
      (fun j ↦ if j = 0 then 1 else 0) ex1_x0 ∧
    ex1_x0 0 = 1 ∧ derivWithin ex1_x0 (Icc 0 2) 0 = 0 ∧
    ∀ t ∈ Icc (0 : ℝ) 2,
      caputoDerivWithin (3 / 2) 0 2 ex1_x0 t - caputoDerivWithin 1 0 2 ex1_x0 t = 0 := by
  let x₀ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hinit : ![x₀ 0, 0, x₀ 1] = ![1, 0, 0] := by ext i; fin_cases i <;> simp [x₀]
  have hred := (ex1_reduction x₀).1 ex1_yhat1 (hinit ▸ ex1_yhat1_solves.1)
  have hsol :
      IsMultiTermCaputoSol (by decide : 1 ≤ 2) ![1, 3 / 2] 0 2 (fun _ y ↦ y 1) x₀ ex1_x0 :=
    isMultiTermCaputoSol_congr (by norm_num) (fun t _ ↦ by simp) hred
  refine ⟨hsol, by simp, ?_, fun t ht ↦ ?_⟩
  · have hd := hsol.iteratedDerivWithin_eq (j := 1) (by
      rw [show Nat.ceil ((![1, 3 / 2] : Fin 2 → ℝ) ⟨2 - 1, by decide⟩) = 2 by
        norm_num; rw [Nat.ceil_eq_iff (by norm_num)]; norm_num]
      omega)
    simpa [iteratedDerivWithin_one, x₀] using hd
  · have heq := hsol.caputoDerivWithin_eq ht
    dsimp only at heq
    have htop : (![1, 3 / 2] : Fin 2 → ℝ) ⟨2 - 1, by decide⟩ = 3 / 2 := by norm_num
    have hlow : (![1, 3 / 2] : Fin 2 → ℝ) ⟨(1 : Fin 2).1 - 1,
        (Nat.sub_le _ _).trans_lt (1 : Fin 2).2⟩ = 1 := by norm_num
    have hne : (1 : Fin 2).1 ≠ 0 := by decide
    rw [htop, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hlow] at heq
    linarith

/-- Verification that `ex1_x1` solves Example 1 (`\label{eqn.ex1}`) on $[0, 2]$ with initial data
$(x_1(0), D x_1(0)) = (0, 1)$. -/
theorem ex1_x1_solves :
    IsMultiTermCaputoSol (by decide : 1 ≤ 2) ![1, 3 / 2] 0 2 (fun _ y ↦ y 1)
      (fun j ↦ if j = 1 then 1 else 0) ex1_x1 ∧
    ex1_x1 0 = 0 ∧ derivWithin ex1_x1 (Icc 0 2) 0 = 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 2,
      caputoDerivWithin (3 / 2) 0 2 ex1_x1 t - caputoDerivWithin 1 0 2 ex1_x1 t = 0 := by
  let x₀ : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hinit : ![x₀ 0, 0, x₀ 1] = ![0, 0, 1] := by ext i; fin_cases i <;> simp [x₀]
  have hred := (ex1_reduction x₀).1 ex1_yhat2 (hinit ▸ ex1_yhat2_solves.1)
  have hsol :
      IsMultiTermCaputoSol (by decide : 1 ≤ 2) ![1, 3 / 2] 0 2 (fun _ y ↦ y 1) x₀ ex1_x1 :=
    isMultiTermCaputoSol_congr (by norm_num) (fun t ht ↦ ex1_yhat2_solves.2.2.1 t ht) hred
  refine ⟨hsol, by simp, ?_, fun t ht ↦ ?_⟩
  · rw [ex1_x1_deriv.2 0 ⟨le_rfl, by norm_num⟩, Real.zero_rpow (by norm_num),
      Real.mittagLefflerOne_zero]
  · have heq := hsol.caputoDerivWithin_eq ht
    dsimp only at heq
    have htop : (![1, 3 / 2] : Fin 2 → ℝ) ⟨2 - 1, by decide⟩ = 3 / 2 := by norm_num
    have hlow : (![1, 3 / 2] : Fin 2 → ℝ) ⟨(1 : Fin 2).1 - 1,
        (Nat.sub_le _ _).trans_lt (1 : Fin 2).2⟩ = 1 := by norm_num
    have hne : (1 : Fin 2).1 ≠ 0 := by decide
    rw [htop, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hlow] at heq
    linarith

/-! ### 3. Example 2: Multi-Order Reduction and Matignon Stability (`eqn.ex4`–`eqn.ex5`) -/

/-- Coefficient matrix $A \in \mathbb{R}^{2 \times 2}$ for the $2$-dimensional multi-order
Caputo system in Example 2 (`\label{eqn.ex4}`). -/
noncomputable def ex2_A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 100000, 1], ![-(22 / 10000), 1 / 10]]

/-- Definitional unfolding of `ex2_A`. -/
lemma ex2_A_def :
    ex2_A = Matrix.of ![![1 / 100000, 1], ![-(22 / 10000), 1 / 10]] := by rfl

/-- Entrywise evaluation lemma for `ex2_A`. -/
@[simp, grind =] theorem ex2_A_apply (i j : Fin 2) :
    ex2_A i j = (![![1 / 100000, 1], ![-(22 / 10000), 1 / 10]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Augmented matrix $A^* \in \mathbb{R}^{3 \times 3}$ for the reduced single-term order-$1/4$
Caputo system in Example 2 (`\label{eqn.ex5}`). -/
noncomputable def ex2_AStar : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![1 / 100000, 0, 1], ![-(22 / 10000), 0, 1 / 10]]

/-- Definitional unfolding of `ex2_AStar`. -/
lemma ex2_AStar_def :
    ex2_AStar = Matrix.of ![![0, 1, 0], ![1 / 100000, 0, 1], ![-(22 / 10000), 0, 1 / 10]] := by
  rfl

/-- Entrywise evaluation lemma for `ex2_AStar`. -/
@[simp, grind =] theorem ex2_AStar_apply (i j : Fin 3) :
    ex2_AStar i j =
      (![![0, 1, 0], ![1 / 100000, 0, 1], ![-(22 / 10000), 0, 1 / 10]] : Fin 3 → Fin 3 → ℝ)
        i j := by
  rfl

/-- Exact characteristic polynomial of `ex2_AStar`:
$\det(\lambda I - A^*) = \lambda^3 - \frac{1}{10} \lambda^2 - \frac{1}{100000} \lambda +
\frac{2201}{1000000}$. -/
theorem ex2_charpoly :
    ex2_AStar.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (1 / 10) * Polynomial.X ^ 2 -
        Polynomial.C (1 / 100000) * Polynomial.X + Polynomial.C (2201 / 1000000) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  have hC : C (100000⁻¹ : ℝ) * C (10⁻¹ : ℝ) + C (22 / 10000 : ℝ) = C (2201 / 1000000 : ℝ) := by
    rw [← C_mul, ← C_add]
    norm_num
  simp only [Fin.isValue, Matrix.charmatrix_apply_eq, ex2_AStar_apply, one_div,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, map_zero, sub_zero,
    Matrix.cons_val_one, Matrix.cons_val, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.charmatrix_apply_ne, map_one, mul_neg, mul_one, neg_zero, mul_zero, zero_ne_one,
    one_ne_zero, neg_mul, one_mul, neg_neg, map_neg, zero_mul, add_zero]
  linear_combination hC

/-- Equivalence on $[0, b]$ ($b > 0$) between the $2$-dimensional multi-order system
(`\label{eqn.ex4}`) and the $3$-dimensional single-term order-$1/4$ system (`\label{eqn.ex5}`). -/
theorem ex2_reduction {b : ℝ} (hb : 0 < b) (x₀ : Fin 2 → ℝ) :
    (∀ x : ℝ → Fin 2 → ℝ,
      IsMultiOrderCaputoSol ![1 / 2, 1 / 4] 0 b (fun _ v ↦ ex2_A *ᵥ v) x₀ x →
      IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 4) 0 b (fun _ y ↦ ex2_AStar *ᵥ y)
        ![x₀ 0, 0, x₀ 1]
        (fun t ↦ ![x t 0, caputoDerivWithin (1 / 4) 0 b (fun s ↦ x s 0) t, x t 1])) ∧
    (∀ y : ℝ → Fin 3 → ℝ,
      IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 4) 0 b (fun _ v ↦ ex2_AStar *ᵥ v)
        ![x₀ 0, 0, x₀ 1] y →
      IsMultiOrderCaputoSol ![1 / 2, 1 / 4] 0 b (fun _ v ↦ ex2_A *ᵥ v) x₀
        (fun t ↦ ![y t 0, y t 2])) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · let yStar : ℝ → Fin 3 → ℝ :=
      fun t ↦ ![x t 0, caputoDerivWithin (1 / 4) 0 b (fun s ↦ x s 0) t, x t 1]
    have hy0 : EqOn (fun s ↦ yStar s 0) (fun s ↦ x s 0) (Icc 0 b) := fun _ _ ↦ rfl
    have hy1 : EqOn (fun s ↦ yStar s 1) (caputoDerivWithin (1 / 4) 0 b (fun s ↦ x s 0))
        (Icc 0 b) := fun _ _ ↦ rfl
    have hy2 : EqOn (fun s ↦ yStar s 2) (fun s ↦ x s 1) (Icc 0 b) := fun _ _ ↦ rfl
    obtain ⟨h0_14, _, h0_at0, h1_14, h_semi⟩ :=
      prp_Cap1 (α := 1 / 2) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hb
        (hx.isContCaputoDiffOn 0)
    rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] at h1_14 h_semi
    refine isMultiOrderCaputoSol_iff.mpr ⟨fun i ↦ ?_, ?_, fun t ht i ↦ ?_⟩
    · fin_cases i
      · exact h0_14.congr hb hy0.symm
      · exact h1_14.congr hb hy1.symm
      · exact (hx.isContCaputoDiffOn 1).congr hb hy2.symm
    · ext i; fin_cases i <;> dsimp only [yStar]
      · exact congrFun hx.at_left 0
      · exact h0_at0
      · exact congrFun hx.at_left 1
    · fin_cases i
      · change caputoDerivWithin (1 / 4) 0 b (fun s ↦ yStar s 0) t = (ex2_AStar *ᵥ yStar t) 0
        rw [caputoDerivWithin_congr hb ht hy0]
        simp [yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · change caputoDerivWithin (1 / 4) 0 b (fun s ↦ yStar s 1) t = (ex2_AStar *ᵥ yStar t) 1
        rw [caputoDerivWithin_congr hb ht hy1, h_semi t ht,
          show (1 / 2 : ℝ) = (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 by norm_num,
          hx.caputoDerivWithin_eq ht 0]
        simp [yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      · change caputoDerivWithin (1 / 4) 0 b (fun s ↦ yStar s 2) t = (ex2_AStar *ᵥ yStar t) 2
        rw [caputoDerivWithin_congr hb ht hy2,
          show (1 / 4 : ℝ) = (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 by norm_num,
          hx.caputoDerivWithin_eq ht 1]
        simp [yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  · let xRed : ℝ → Fin 2 → ℝ := fun t ↦ ![y t 0, y t 2]
    have hx0 : EqOn (fun s ↦ xRed s 0) (fun s ↦ y s 0) (Icc 0 b) := fun _ _ ↦ rfl
    have hx1 : EqOn (fun s ↦ xRed s 1) (fun s ↦ y s 2) (Icc 0 b) := fun _ _ ↦ rfl
    have hce : Nat.ceil (1 / 2 : ℝ) = 1 :=
      (Nat.ceil_eq_iff Nat.one_ne_zero).mpr (by norm_num)
    have hfl : Nat.floor (1 / 4 : ℝ) = 0 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
    have hceil : Nat.ceil ((1 / 4 : ℝ) + 1 / 4) = Nat.floor (1 / 4 : ℝ) + 1 := by
      rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, hce, hfl]
    have hdy0 : EqOn (caputoDerivWithin (1 / 4) 0 b (fun s ↦ y s 0)) (fun s ↦ y s 1) (Icc 0 b) :=
      fun t ht ↦ by
        rw [hy.caputoDerivWithin_eq ht 0]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    obtain ⟨h0_12, h_semi⟩ := thm_Cap3_part2 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hceil hb (hy.isContCaputoDiffOn 0)
      ((hy.isContCaputoDiffOn 1).congr hb hdy0.symm)
      fun _ ↦ by
        rw [hdy0 ⟨le_rfl, hb.le⟩]
        dsimp only
        rw [congrFun hy.at_left 1]
        simp
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at h0_12 h_semi
    refine isMultiOrderCaputoSol_iff.mpr ⟨fun i ↦ ?_, ?_, fun t ht i ↦ ?_⟩
    · fin_cases i
      · exact h0_12.congr hb hx0.symm
      · exact (hy.isContCaputoDiffOn 2).congr hb hx1.symm
    · ext i; fin_cases i <;> dsimp only [xRed]
      · exact congrFun hy.at_left 0
      · exact congrFun hy.at_left 2
    · fin_cases i
      · change caputoDerivWithin (1 / 2) 0 b (fun s ↦ xRed s 0) t = (ex2_A *ᵥ xRed t) 0
        rw [caputoDerivWithin_congr hb ht hx0, ← h_semi t ht,
          caputoDerivWithin_congr hb ht hdy0, hy.caputoDerivWithin_eq ht 1]
        simp [xRed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      · change caputoDerivWithin (1 / 4) 0 b (fun s ↦ xRed s 1) t = (ex2_A *ᵥ xRed t) 1
        rw [caputoDerivWithin_congr hb ht hx1, hy.caputoDerivWithin_eq ht 2]
        simp [xRed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Algebraic verification of Matignon sectorial stability of order $1/4$ for `ex2_AStar`:
every complex root $z$ of `ex2_AStar.charpoly` lies outside the closed sector
$|\arg z| \le \pi / 8$ (in fact $\mathrm{Re}(z) \le 0$ or $\mathrm{Re}(z) < |\mathrm{Im}(z)|$, so
$|\arg z| > \pi / 4 > \pi / 8$). -/
theorem ex2_isMatignonStable : ex2_AStar.IsMatignonStable (1 / 4) := by
  rw [Matrix.isMatignonStable_iff]
  intro z hz
  rw [ex2_charpoly] at hz
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Complex.coe_algebraMap] at hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; norm_num at hz
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hz_eq : z = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [x, y]
  have hre : x ^ 3 - 3 * x * y ^ 2 - (1 / 10) * (x ^ 2 - y ^ 2) - (1 / 100000) * x +
      2201 / 1000000 = 0 := by
    have hr := congrArg Complex.re hz
    rw [hz_eq] at hr
    simp [pow_two, pow_three] at hr
    linarith
  have him : y * (3 * x ^ 2 - y ^ 2 - x / 5 - 1 / 100000) = 0 := by
    have hi := congrArg Complex.im hz
    rw [hz_eq] at hi
    simp [pow_two, pow_three] at hi
    linarith
  have hsect : x ≤ 0 ∨ x < |y| := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hx_pos, hy_le⟩ := hnot
    have hy2_le : y ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
    rcases eq_or_ne y 0 with hy0 | hy_ne
    · rw [hy0] at hre
      have hpos : 0 < 1000000 * x ^ 3 - 100000 * x ^ 2 - 10 * x + 2201 := by
        nlinarith [sq_nonneg (x - 2 / 27), sq_nonneg (x - 1), hx_pos]
      linarith
    · have hy2_eq : y ^ 2 = 3 * x ^ 2 - x / 5 - 1 / 100000 := by
        have hq := (mul_eq_zero.mp him).resolve_left hy_ne
        linarith
      have hquad : 2 * x ^ 2 - x / 5 - 1 / 100000 ≤ 0 := by linarith
      have hx_ub : x ≤ 1001 / 10000 := by
        by_contra hgt
        push Not at hgt
        nlinarith
      have hsub : -8 * x ^ 3 + 4 / 5 * x ^ 2 - 999 / 50000 * x + 22 / 10000 = 0 := by
        linear_combination hre + (3 * x - 1 / 10) * hy2_eq
      have h8 : 8 * x ^ 2 * (x - 1 / 10) ≤ 8 * (1001 / 10000 : ℝ) ^ 2 * (1 / 10000) := by
        rcases le_or_gt x (1 / 10) with hle | hgt
        · have h1 : 8 * x ^ 2 * (x - 1 / 10) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          exact h1.trans (by positivity)
        · exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
      linarith
  rcases le_or_gt x 0 with hx_le | hx_pos
  · have hpi2 : Real.pi / 2 ≤ |z.arg| := by
      by_contra hlt
      push Not at hlt
      rcases Complex.abs_arg_lt_pi_div_two_iff.mp hlt with hpos | h0
      · exact absurd hpos (not_lt.mpr hx_le)
      · exact hz_ne h0
    linarith [Real.pi_pos]
  · have hx_lt : x < |y| := hsect.resolve_left (not_le.mpr hx_pos)
    have hpi4 : Real.pi / 4 < |z.arg| := by
      by_contra hle
      push Not at hle
      have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos z.arg := by
        rw [← Real.cos_abs z.arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hle
      have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos z.arg ^ 2 := by
        have hp : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
        nlinarith [Real.cos_pi_div_four, Real.sqrt_nonneg 2]
      have hsin_le : Real.sin z.arg ^ 2 ≤ Real.cos z.arg ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq z.arg]
      rw [Complex.sin_arg, Complex.cos_arg hz_ne, div_pow, div_pow] at hsin_le
      have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
      have him_re : y ^ 2 ≤ x ^ 2 := (div_le_div_iff_of_pos_right hnorm_pos).mp hsin_le
      nlinarith [sq_abs y]
    linarith [Real.pi_pos]

/-- Every global solution `xStar` to the reduced order-$1/4$ Example 2 system (`\label{eqn.ex5}`)
decays to $0$ as $t \to \infty$, solves `eqn.ex5` on every $[0, b]$ ($b > 0$), and when
`xStar 0 1 = 0` its projection $(x^*_0, x^*_2)$ solves the original $2$-dimensional multi-order
system (`\label{eqn.ex4}`) on every $[0, b]$ and converges to $0$ as $t \to \infty$. -/
theorem ex2_asymptotic_decay {xStar : ℝ → Fin 3 → ℝ}
    (hx : ex2_AStar.IsCaputoLinearSol (1 / 4) 0 xStar) :
    Tendsto xStar atTop (𝓝 0) ∧
    (∀ b > 0, IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 4) 0 b
      (fun _ v ↦ ex2_AStar *ᵥ v) (xStar 0) xStar) ∧
    (xStar 0 1 = 0 →
      (∀ b > 0, IsMultiOrderCaputoSol ![1 / 2, 1 / 4] 0 b (fun _ v ↦ ex2_A *ᵥ v)
        ![xStar 0 0, xStar 0 2] (fun t ↦ ![xStar t 0, xStar t 2])) ∧
      Tendsto (fun t ↦ ![xStar t 0, xStar t 2]) atTop (𝓝 0)) := by
  have htend : Tendsto xStar atTop (𝓝 0) :=
    ex2_isMatignonStable.tendsto_atTop_zero (by norm_num) (by norm_num) hx
  have hsol : ∀ b > 0, IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 4) 0 b
      (fun _ v ↦ ex2_AStar *ᵥ v) (xStar 0) xStar := fun b hb ↦
    isMultiOrderCaputoSol_of_matrix_isCaputoLinearSol (by norm_num) (by norm_num) hb hx
  refine ⟨htend, hsol, fun h1 ↦ ⟨fun b hb ↦ ?_, ?_⟩⟩
  · have hinit : xStar 0 = ![xStar 0 0, 0, xStar 0 2] := by
      ext i; fin_cases i <;> simp [h1]
    exact (ex2_reduction hb ![xStar 0 0, xStar 0 2]).2 xStar (hinit ▸ hsol b hb)
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · simpa using (tendsto_pi_nhds.mp htend) 0
    · simpa using (tendsto_pi_nhds.mp htend) 2

/-- Non-smoothness remark (`main.tex:922`): no nontrivial solution of the reduced order-$1/4$
Example 2 system (`\label{eqn.ex5}`) on $[0, b]$ ($b > 0$) belongs to $C^1([0, b])$. -/
theorem ex2_sol_not_contDiffOn_one {b : ℝ} (hb : 0 < b) {y₀ : Fin 3 → ℝ} (hy₀ : y₀ ≠ 0)
    {y : ℝ → Fin 3 → ℝ}
    (hy : IsMultiOrderCaputoSol (fun _ : Fin 3 ↦ 1 / 4) 0 b (fun _ v ↦ ex2_AStar *ᵥ v) y₀ y) :
    ¬ ContDiffOn ℝ 1 y (Icc 0 b) := by
  intro hcd
  have hceil : Nat.ceil (1 / 4 : ℝ) = 1 :=
    (Nat.ceil_eq_iff Nat.one_ne_zero).mpr (by norm_num)
  have hnonnat : ∀ n : ℕ, (1 / 4 : ℝ) ≠ (n : ℝ) := fun n hn ↦ by
    rcases n with _ | n
    · norm_num at hn
    · push_cast at hn; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmul : ex2_AStar *ᵥ y₀ = 0 := by
    ext i
    have hyi : ContDiffOn ℝ (Nat.ceil (1 / 4 : ℝ)) (fun t ↦ y t i) (Icc 0 b) := by
      rw [hceil]
      exact (contDiffOn_pi.mp hcd) i
    have h0 := (isContCaputoDiffOn_of_contDiffOn_ceil (by norm_num : (0 : ℝ) ≤ 1 / 4) hb hyi).2.2
      hnonnat
    have heq := hy.caputoDerivWithin_eq ⟨le_rfl, hb.le⟩ i
    rw [hy.at_left] at heq
    exact heq.symm.trans h0
  have hdet : ex2_AStar.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [Fin.isValue, ex2_AStar_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  exact hy₀ (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

end Papers.arxiv_2107_08914
