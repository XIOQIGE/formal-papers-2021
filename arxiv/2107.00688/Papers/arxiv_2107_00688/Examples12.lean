module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.BispectralTheta
public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.Examples12Algebra
public import Papers.arxiv_2107_00688.IntegralOperatorBridge
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.SlepianPolyComm
public import Papers.arxiv_2107_00688.ThetaPotentials

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2107_00688.Darboux

/-!
# Section 5 Examples 1 and 2: Deformed Bessel Commuting Operators and Notes

Formalization of Section 5.1 (Example 1, `main.tex` L848–1108) and Section 5.2 (Example 2,
`main.tex` L1113–1241) of `arXiv:2107.00688`, including Case-1 printed-formula disproofs and sharp
repairs for the kernel closed forms (`L914`, `L1161`) and the second commuting differential
operator (`L1204`). Symbolic coefficient tables and fast commutator reductions are in
`Papers/arxiv_2107_00688/Examples12Algebra.lean`.

## Main declarations

* Example 1: `Papers.arxiv_2107_00688.K₁`, `K₁_def`, `K₁_apply`, `K₁_continuous_and_smooth`,
  `K₁_closedForm`, `K₁Literal`, `K₁Literal_def`, `K₁Literal_apply`, `K₁_literal_sign_false`,
  `ex1a₂`, `ex1a₁`, `ex1a₀`, `ex1DivCoeffs`, `ex1DivCoeffs_def`, `ex1DivCoeffs_even`,
  `ex1DivDiffOp`, `ex1NiceDiffOp`, `ex1DivDiffOp_eq_nice`, `ex1_commutes`, `ex1_nonvacuity`
  (with `ex1NiceTerms`, `ex1DivLPolys` from `Examples12Algebra`).
* Example 2: `Papers.arxiv_2107_00688.K₂`, `K₂_def`, `K₂_apply`, `K₂_continuous_and_smooth`,
  `K₂_closedForm`, `K₂_monic_closedForm`, `K₂Literal`, `K₂Literal_def`, `K₂Literal_apply`,
  `K₂_literal_sign_false`, `K₂_minus_sign_false`, `ex2DivCoeffs`, `ex2DivCoeffs_def`,
  `ex2DivCoeffs_apply`, `ex2DivCoeffs_three`, `ex2DivCoeffs_even`, `ex2DivDiffOp`,
  `ex2NiceDiffOp`, `ex2NiceDiffOp_monic_eq`, `ex2PrintedNiceDiffOp`,
  `ex2PrintedMonicNiceDiffOp`, `ex2DivDiffOp_eq_nice`, `ex2_commutes`, `ex2_nonvacuity`,
  `ex2_printed_nice2_not_comm` (with `ex2NiceTerms`, `ex2DivLPolys` from `Examples12Algebra`).

## Source correspondence

* Section 5.1 (`main.tex` lines 848–1108) and Section 5.2 (`main.tex` lines 1113–1241) of
  `main.tex` (`arXiv:2107.00688`).

## Formalization notes

* `main.tex` line 914 (`K₁_literal_sign_false`): reversed numerator sign in the Christoffel–Darboux
  term of `K₁`.
* `main.tex` line 1161 (`K₂_literal_sign_false`, `K₂_minus_sign_false`): reversed numerator sign in
  the Christoffel–Darboux term and `-` instead of `+` in the rank-one perturbation term of `K₂`.
* `main.tex` line 1204 (`ex2_printed_nice2_not_comm`): printed `+ 3 G² t₂ 𝔸₁` fails to commute
  (both literally and with `t̃₂ = (4/3) t₂`); the sharp operator has `+ 4 G⁴ t₂ 𝔸₁ = + 3 G⁴ t̃₂ 𝔸₁`.
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff


/-! ### Shared Analytic Helpers -/

private theorem intervalIntegrable_of_continuousOn_Icc_of_eq_Ioc {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc 0 T))
    (heq : ∀ x ∈ Set.Ioc 0 T, f x = g x) :
    IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
    (fun x hx ↦ (heq x hx).symm) measurableSet_Ioc

private theorem iterate_const_mul_op (c : ℂ) (Op : (ℝ → ℂ) → ℝ → ℂ)
    (hlin : ∀ (a : ℂ) (f : ℝ → ℂ) (x : ℝ), Op (fun y ↦ a * f y) x = a * Op f x) :
    ∀ (j : ℕ) (f : ℝ → ℂ) (x : ℝ),
      (fun v s ↦ c * Op v s)^[j] f x = c ^ j * Op^[j] f x
  | 0, _, _ => by simp
  | j + 1, f, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (fun v s ↦ c * Op v s)^[j] f = fun y ↦ c ^ j * Op^[j] f y :=
      funext fun y ↦ iterate_const_mul_op c Op hlin j f y
    rw [heq, hlin, pow_succ']; ring

private theorem slepianDiffOp_const_mul (G T : ℂ) (μ : ℕ) (a : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    slepianDiffOp G T μ (fun y ↦ a * f y) x = a * slepianDiffOp G T μ f x := by
  have hd : deriv (fun y ↦ a * f y) = fun y ↦ a * deriv f y :=
    funext fun _ ↦ deriv_const_mul_field a
  have hd2 : deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv (fun y ↦ a * f y) t) x =
      a * deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv f t) x := by
    rw [hd, show (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * (a * deriv f t)) =
      fun t : ℝ ↦ a * ((G ^ 2 - (t : ℂ) ^ 2) * deriv f t) from funext fun _ ↦ by ring,
      deriv_const_mul_field]
  simp only [slepianDiffOp_apply, hd2]; ring

private theorem lpoly_eval_even (G T p₁ p₂ : ℂ) {a : LPoly}
    (heven : ∀ x ∈ a, x.1.zExp % 2 = 0) (z : ℝ) :
    LPoly.eval G T p₁ p₂ ((-z : ℝ) : ℂ) a = LPoly.eval G T p₁ p₂ (z : ℂ) a := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨⟨e, m⟩, c⟩
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (show e % 2 = 0 from heven _ List.mem_cons_self)
    rw [LPoly.eval_cons, LPoly.eval_cons, LKey.eval_apply, LKey.eval_apply,
      ih fun y hy ↦ heven y (List.mem_cons_of_mem _ hy)]
    simp only [Complex.ofReal_neg]
    rw [hq, zpow_mul, zpow_two, neg_mul_neg, ← zpow_two, ← zpow_mul]

private theorem contDiffOn_const_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {s : Set E} (c : ℂ) (hf : ContDiffOn ℝ ∞ f s) (hf0 : ∀ x ∈ s, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ c / f x) s :=
  (contDiffOn_const.mul (hf.inv hf0)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm

private theorem contDiffOn_of_lpoly_eq {G T p₁ p₂ : ℂ} {lp : LPoly} {f : ℝ → ℂ} {c : ℂ}
    (hc : c ≠ 0) (heq : ∀ t : ℝ, t ≠ 0 → LPoly.eval G T p₁ p₂ (t : ℂ) lp = c * f t) :
    ContDiffOn ℝ ∞ f {0}ᶜ :=
  ((contDiffOn_const (c := c⁻¹)).mul (LPoly.contDiffOn_eval G T p₁ p₂ lp)).congr fun t ht ↦ by
    simp [heq t ht, inv_mul_cancel_left₀ hc]

private theorem besselJReducedFactor_zero (n : ℕ) :
    besselJReducedFactor n 0 = (n.factorial : ℂ)⁻¹ := by
  rw [besselJReducedFactor_def]
  have hs := Complex.hasSum_regularizedHGFun (a := 0) (b := {(n : ℂ) + 1}) (by simp) 0
  have h1 : HasSum (fun k : ℕ ↦ Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} k * (0 : ℂ) ^ k)
      (Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} 0) := by
    convert hasSum_single (0 : ℕ) (f := fun k : ℕ ↦
      Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} k * (0 : ℂ) ^ k)
      (fun k hk ↦ by simp [hk]) using 1
    simp
  rw [show (-(0 / 2 : ℂ) ^ 2) = 0 by simp, hs.unique h1,
    Complex.regularizedHGFunCoeff_zero_singleton, Nat.cast_zero, add_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul, Complex.Gamma_nat_eq_factorial]

private theorem exists_pos_besselEigenfn_pos (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z : ℝ, 0 < x → x ≤ 1 → 0 < z → z ≤ δ → 0 < besselEigenfn n x z := by
  have h0 : 0 < Real.besselJOrderReduced (n : ℝ) 0 := by
    rw [Real.besselJOrderReduced_zero]; exact inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  have hmem : {w : ℝ | 0 < Real.besselJOrderReduced (n : ℝ) w} ∈ 𝓝 (0 : ℝ) :=
    continuousAt_const.eventually_lt
      (Real.contDiff_besselJOrderReduced (n : ℝ)).continuous.continuousAt h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min 1 (Real.sqrt (r / 2)), lt_min zero_lt_one (Real.sqrt_pos.mpr (half_pos hr)), ?_⟩
  intro x z hx hx1 hz hzδ
  have hxz_pos : 0 < x * z := mul_pos hx hz
  have hxz_sq : (x * z) ^ 2 < r := by
    have h1 : (x * z) ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) (mul_le_of_le_one_left hz.le hx1)
    have h2 : z ^ 2 ≤ r / 2 := by
      calc z ^ 2 ≤ (Real.sqrt (r / 2)) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg (r / 2)]) (hzδ.trans (min_le_right _ _))
        _ = r / 2 := Real.sq_sqrt (half_pos hr).le
    linarith
  have hred : 0 < Real.besselJOrderReduced (n : ℝ) ((x * z) ^ 2) := hball <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]; exact hxz_sq
  rw [besselEigenfn_apply, Real.besselJ_eq_rpow_mul_besselJOrderReduced]; positivity

private theorem slepianKernel_re_pos {n : ℕ} {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hpos : ∀ x ∈ Set.Ioc 0 1, 0 < besselEigenfn n x z₁ ∧ 0 < besselEigenfn n x z₂) :
    0 < (slepianKernel n 1 z₁ z₂).re := by
  have heq : slepianKernel n 1 z₁ z₂ =
      ((∫ x in (0 : ℝ)..1, besselEigenfn n x z₁ * besselEigenfn n x z₂ : ℝ) : ℂ) := by
    rw [slepianKernel_def, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hc : (∫ x in Set.Ioc (0 : ℝ) 1, slepianEigenfn n x z₁ * slepianEigenfn n x z₂) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ((besselEigenfn n x z₁ * besselEigenfn n x z₂ : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [slepianEigenfn_eq_besselEigenfn n hx.1.le hz₁.le,
          slepianEigenfn_eq_besselEigenfn n hx.1.le hz₂.le]; push_cast; rfl
    rw [hc]; exact integral_ofReal
  rw [heq, Complex.ofReal_re]
  have hcont : ∀ z : ℝ, 0 ≤ z → ContinuousOn (fun x ↦ besselEigenfn n x z) (Set.Icc 0 1) :=
    fun z hz ↦ (Complex.continuous_re.comp (continuous_slepianEigenfn_left n z)).continuousOn.congr
      fun x hx ↦ by
        simp only [Function.comp_apply, slepianEigenfn_eq_besselEigenfn n hx.1 hz,
          Complex.ofReal_re]
  exact intervalIntegral.integral_pos zero_lt_one ((hcont z₁ hz₁.le).mul (hcont z₂ hz₂.le))
    (fun x hx ↦ (mul_pos (hpos x hx).1 (hpos x hx).2).le)
    ⟨1, ⟨zero_le_one, le_rfl⟩,
      mul_pos (hpos 1 ⟨zero_lt_one, le_rfl⟩).1 (hpos 1 ⟨zero_lt_one, le_rfl⟩).2⟩

private theorem besselDarboux_kernel_closedForm {n : ℕ} (hn : 1 ≤ n)
    {U φ₀ denom : ℝ → ℝ} (cNum : ℂ) {ft : ℝ → ℝ → ℂ} {T z₁ z₂ : ℝ} (hT : 0 < T)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0)
    (hφ₀_cd : ∀ t ∈ Set.Ioo 0 T, ContDiffAt ℝ 2 φ₀ t)
    (hφ₀_ne : ∀ t ∈ Set.Ioo 0 T, φ₀ t ≠ 0)
    (hzero : ∀ t ∈ Set.Ioo 0 T, ODE.schrodingerOp U φ₀ t = 0)
    (heig : ∀ t ∈ Set.Ioo 0 T, ∀ z : ℝ, z ≠ 0 →
      schrodingerOpℂ U (fun s ↦ slepianEigenfn n s z) t = (z : ℂ) ^ 2 * slepianEigenfn n t z)
    (hden_cont : ContinuousOn denom (Set.Icc 0 T))
    (hden_ne : ∀ t ∈ Set.Ioc 0 T, denom t ≠ 0) (hc0 : cNum = 0 ∨ denom 0 ≠ 0)
    (hft_def : ∀ t z : ℝ, ft t z = darbouxEigenfn φ₀ (fun s ↦ slepianEigenfn n s z) (z : ℂ) t)
    (hft_eq : ∀ t ∈ Set.Ioc 0 T, ∀ z : ℝ, z ≠ 0 →
      ft t z = (cNum / ((t : ℂ) * (denom t : ℂ) * (z : ℂ))) * slepianEigenfn n t z -
        slepianEigenfn (n + 1) t z) :
    ∫ t in (0 : ℝ)..T, ft t z₁ * ft t z₂ =
      ((z₂ : ℂ) * slepianEigenfn (n + 1) T z₁ * slepianEigenfn n T z₂ -
        (z₁ : ℂ) * slepianEigenfn n T z₁ * slepianEigenfn (n + 1) T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
      (cNum * slepianEigenfn n T z₁ * slepianEigenfn n T z₂) /
        ((denom T : ℂ) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  let Gfn : ℕ → ℝ → ℝ → ℂ := fun k t z ↦
    (z : ℂ) ^ (1 / 2 : ℂ) * ((z : ℂ) / 2) ^ k * besselJReducedFactor k ((t * z : ℝ) : ℂ)
  have hslep : ∀ (k : ℕ) (t z : ℝ),
      slepianEigenfn k t z = (Real.sqrt t : ℂ) * (t : ℂ) ^ k * Gfn k t z := by
    intro k t z
    rw [slepianEigenfn_apply, complex_besselJ_eq_pow_mul_reduced k,
      (show (((t * z : ℝ) : ℂ) / 2) ^ k = (t : ℂ) ^ k * ((z : ℂ) / 2) ^ k by
        rw [Complex.ofReal_mul, mul_div_assoc, mul_pow])]
    dsimp only [Gfn]; ring
  have hG_cont : ∀ (k : ℕ) (z : ℝ), Continuous fun t : ℝ ↦ Gfn k t z := fun k z ↦
    continuous_const.mul ((contDiff_besselJReducedFactor_real k).continuous.comp
      (continuous_id.mul continuous_const))
  have hprod : ∀ t : ℝ, 0 < t → cNum * (t : ℂ) ^ (2 * n) * Gfn n t z₁ * Gfn n t z₂ =
      cNum * slepianEigenfn n t z₁ * slepianEigenfn n t z₂ / (t : ℂ) := by
    intro t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt ht.le
    rw [hslep n t z₁, hslep n t z₂, two_mul, pow_add]; field_simp [htC]; rw [← hsq]; ring
  let F : ℝ → ℂ := fun t ↦
    ((z₂ : ℂ) * slepianEigenfn (n + 1) t z₁ * slepianEigenfn n t z₂ -
      (z₁ : ℂ) * slepianEigenfn n t z₁ * slepianEigenfn (n + 1) t z₂) /
      ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
    (cNum * (t : ℂ) ^ (2 * n) * Gfn n t z₁ * Gfn n t z₂) /
      ((denom t : ℂ) * (z₁ : ℂ) * (z₂ : ℂ))
  have hF_eq : ∀ t ∈ Set.Ioc 0 T, F t =
      ((z₁ : ℂ) * slepianEigenfn n t z₁ * ft t z₂ -
        (z₂ : ℂ) * ft t z₁ * slepianEigenfn n t z₂) / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) := by
    intro t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hdenC : (denom t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden_ne t ht)
    rw [hft_eq t ht z₁ hz₁, hft_eq t ht z₂ hz₂]; dsimp only [F]; rw [hprod t ht.1]
    field_simp [hz₁C, hz₂C, htC, hdenC, hdiff]; ring
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have h1 := continuous_slepianEigenfn_left n
    have h2 := continuous_slepianEigenfn_left (n + 1)
    have hp1 : Continuous fun t : ℝ ↦
        ((z₂ : ℂ) * slepianEigenfn (n + 1) t z₁ * slepianEigenfn n t z₂ -
          (z₁ : ℂ) * slepianEigenfn n t z₁ * slepianEigenfn (n + 1) t z₂) /
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) :=
      (((continuous_const.mul (h2 z₁)).mul (h1 z₂)).sub
        ((continuous_const.mul (h1 z₁)).mul (h2 z₂))).div_const _
    refine hp1.continuousOn.add ?_
    rcases hc0 with rfl | hden0
    · simpa using (continuousOn_const (c := (0 : ℂ))).congr fun _ _ ↦ by simp
    · have hden_icc : ∀ t ∈ Set.Icc 0 T, denom t ≠ 0 := fun t ht ↦
        ht.1.eq_or_lt.elim (fun h ↦ h ▸ hden0) fun ht_pos ↦ hden_ne t ⟨ht_pos, ht.2⟩
      exact (((continuous_const.mul (Complex.continuous_ofReal.pow (2 * n))).mul
          (hG_cont n z₁)).mul (hG_cont n z₂)).continuousOn.div
        (((Complex.continuous_ofReal.comp_continuousOn hden_cont).mul continuousOn_const).mul
          continuousOn_const)
        fun t ht ↦ mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hden_icc t ht)) hz₁C) hz₂C
  have hI_int : IntervalIntegrable (fun x ↦ ft x z₁ * ft x z₂) volume 0 T := by
    rcases hc0 with rfl | hden0
    · refine intervalIntegrable_of_continuousOn_Icc_of_eq_Ioc hT.le
        (((continuous_slepianEigenfn_left (n + 1) z₁).mul
          (continuous_slepianEigenfn_left (n + 1) z₂)).continuousOn) fun x hx ↦ ?_
      rw [hft_eq x hx z₁ hz₁, hft_eq x hx z₂ hz₂]; simp
    · have hden_icc : ∀ x ∈ Set.Icc 0 T, denom x ≠ 0 := fun x hx ↦
        hx.1.eq_or_lt.elim (fun h ↦ h ▸ hden0) fun hx_pos ↦ hden_ne x ⟨hx_pos, hx.2⟩
      let R : ℝ → ℝ → ℂ := fun x z ↦
        (cNum / ((denom x : ℂ) * (z : ℂ))) * Gfn n x z - (x : ℂ) ^ 2 * Gfn (n + 1) x z
      have hR_cont : ∀ z : ℝ, z ≠ 0 → ContinuousOn (fun x ↦ R x z) (Set.Icc 0 T) := fun z hz ↦
        ((continuousOn_const.div ((Complex.continuous_ofReal.comp_continuousOn hden_cont).mul
            continuousOn_const) fun x hx ↦ mul_ne_zero
              (Complex.ofReal_ne_zero.mpr (hden_icc x hx)) (Complex.ofReal_ne_zero.mpr hz)).mul
          (hG_cont n z).continuousOn).sub
          (((Complex.continuous_ofReal.pow 2).mul (hG_cont (n + 1) z)).continuousOn)
      have hg_cont : ContinuousOn (fun x : ℝ ↦
          (x : ℂ) * ((x : ℂ) ^ (n - 1)) ^ 2 * R x z₁ * R x z₂) (Set.Icc 0 T) :=
        (((Complex.continuous_ofReal.mul ((Complex.continuous_ofReal.pow (n - 1)).pow 2))
          |>.continuousOn).mul (hR_cont z₁ hz₁)).mul (hR_cont z₂ hz₂)
      refine intervalIntegrable_of_continuousOn_Icc_of_eq_Ioc hT.le hg_cont fun x hx ↦ ?_
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have hsq : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hx.1.le
      have hxn : (x : ℂ) ^ n = (x : ℂ) * (x : ℂ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      have hxnp : (x : ℂ) ^ (n + 1) = (x : ℂ) ^ (n - 1) * (x : ℂ) ^ 2 := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      have hftR : ∀ z : ℝ, z ≠ 0 → ft x z = (Real.sqrt x : ℂ) * (x : ℂ) ^ (n - 1) * R x z :=
        fun z hz ↦ by
          rw [hft_eq x hx z hz, hslep n x z, hslep (n + 1) x z, hxn, hxnp]
          dsimp only [R]; field_simp [hxC]
      rw [hftR z₁ hz₁, hftR z₂ hz₂]
      linear_combination (((x : ℂ) ^ (n - 1)) ^ 2 * R x z₁ * R x z₂) * hsq
  have hF_der : ∀ x ∈ Set.Ioo 0 T, HasDerivAt F (ft x z₁ * ft x z₂) x := by
    intro x hx
    have hd := hasDerivAt_darboux_christoffel_darboux (U := U) (φ₀ := φ₀)
      (ψ₁ := fun t ↦ slepianEigenfn n t z₁) (ψ₂ := fun t ↦ slepianEigenfn n t z₂)
      hz₁C hz₂C hdiff (hφ₀_cd x hx)
      ((contDiffAt_slepianEigenfn_left n hx.1 hz₁).of_le (by norm_num))
      ((contDiffAt_slepianEigenfn_left n hx.1 hz₂).of_le (by norm_num))
      (hφ₀_ne x hx) (hzero x hx) (heig x hx z₁ hz₁) (heig x hx z₂ hz₂)
    have hev : (fun t ↦ ((z₁ : ℂ) * slepianEigenfn n t z₁ * ft t z₂ -
        (z₂ : ℂ) * ft t z₁ * slepianEigenfn n t z₂) / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)) =ᶠ[𝓝 x] F :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ (hF_eq t ⟨ht.1, ht.2.le⟩).symm
    exact (by simpa only [← hft_def] using hd :
      HasDerivAt _ (ft x z₁ * ft x z₂) x).congr_of_eventuallyEq hev.symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_der hI_int]
  have hF0 : F 0 = 0 := by simp [F, zero_pow (by omega : 2 * n ≠ 0)]
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hdenTC : (denom T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden_ne T ⟨hT, le_rfl⟩)
  rw [hF0, sub_zero]; dsimp only [F]; rw [hprod T hT]; field_simp [hTC, hdenTC, hz₁C, hz₂C]

/-! ### Part A: First Darboux–Bessel Kernel and Commuting Differential Operator -/

/-- Integral kernel `K₁(t₁, T; z₁, z₂) = ∫₀ᵀ \widetilde{f}_1(x, z₁) \widetilde{f}_1(x, z₂) dx`. -/
noncomputable def K₁ (t₁ T z₁ z₂ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, ftilde₁ t₁ x z₁ * ftilde₁ t₁ x z₂

theorem K₁_def (t₁ T z₁ z₂ : ℝ) :
    K₁ t₁ T z₁ z₂ = ∫ x in (0 : ℝ)..T, ftilde₁ t₁ x z₁ * ftilde₁ t₁ x z₂ := by simp [K₁]

@[simp] theorem K₁_apply (t₁ T z₁ z₂ : ℝ) :
    K₁ t₁ T z₁ z₂ = ∫ x in (0 : ℝ)..T, ftilde₁ t₁ x z₁ * ftilde₁ t₁ x z₂ := by simp [K₁]

/-- Continuity on `ℝ × ℝ` and `C^∞` smoothness on `{0}ᶜ × {0}ᶜ` for `K₁`. -/
theorem K₁_continuous_and_smooth (t₁ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hθ : ∀ x ∈ Set.Icc 0 T, theta₂ t₁ x ≠ 0) :
    Continuous (Function.uncurry (K₁ t₁ T)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (K₁ t₁ T)) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  let R₁ : ℝ → ℝ → ℂ := fun x z ↦
    ((t₁ : ℂ) / (theta₂ t₁ x : ℂ)) * besselJReducedFactor 1 ((x * z : ℝ) : ℂ) -
      (((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)
  refine contDiffOn_bivEigenfnKernel hT (φ := ftilde₁ t₁) (R := R₁) (K := K₁ t₁ T)
    ?_ ?_ (K₁_apply t₁ T)
  · intro x hx z; by_cases hz : z = 0
    · subst hz; simp [ftilde₁_apply]
    · exact ftilde₁_eq_reduced t₁ hx.1 (hθ x (Set.Ioc_subset_Icc_self hx)) hz
  · have hq1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (t₁ : ℂ) / (theta₂ t₁ q.1 : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      contDiffOn_const_div (t₁ : ℂ)
        ((Complex.ofRealCLM.contDiff.comp ((contDiff_theta₂ t₁).comp contDiff_fst)).contDiffOn)
        fun q hq ↦ Complex.ofReal_ne_zero.mpr (hθ q.1 (Set.uIcc_of_le hT ▸ hq.1))
    have hxz : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 * q.2) := contDiff_fst.mul contDiff_snd
    have hsq : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ ((q.1 : ℂ) * (q.2 : ℂ)) ^ 2 / 4)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).pow 2).div_const 4).contDiffOn
    exact (hq1.mul ((contDiff_besselJReducedFactor_real 1).comp hxz).contDiffOn).sub
      (hsq.mul ((contDiff_besselJReducedFactor_real 2).comp hxz).contDiffOn)

/-- Repaired Christoffel–Darboux closed form for `K₁(t₁, T; z₁, z₂)`. -/
theorem K₁_closedForm (t₁ : ℝ) {T z₁ z₂ : ℝ} (hT : 0 < T)
    (hθ : ∀ x ∈ Set.Ioc 0 T, theta₂ t₁ x ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₁ t₁ T z₁ z₂ =
      ((z₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 1 T z₂ -
        (z₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 2 T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
      (2 * (t₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 1 T z₂) /
        (((t₁ : ℂ) + (T : ℂ) ^ 2) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by
  have hc0 : (2 * (t₁ : ℂ) = 0 ∨ theta₂ t₁ 0 ≠ 0) :=
    (eq_or_ne t₁ 0).elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr (by simpa [theta₂_apply])
  have h := besselDarboux_kernel_closedForm (n := 1) le_rfl (U := V₁)
    (φ₀ := fun t ↦ theta₂ t₁ t / theta₁ t) (denom := theta₂ t₁) (cNum := 2 * (t₁ : ℂ))
    (ft := ftilde₁ t₁) hT hz₁ hz₂ hdiff
    (fun t ht ↦ ((contDiff_theta₂ t₁).contDiffAt.div (contDiffAt_theta₁ ht.1)
      (by simp [(Real.sqrt_pos.mpr ht.1).ne'])).of_le (by norm_num))
    (fun t ht ↦ div_ne_zero (hθ t ⟨ht.1, ht.2.le⟩) (by simp [(Real.sqrt_pos.mpr ht.1).ne']))
    (fun t ht ↦ schrodingerOp_V₁_zeroMode t₁ ht.1)
    (fun t ht z hz ↦ schrodingerOpℂ_V₁_eigenfn ht.1 hz)
    (contDiff_theta₂ t₁).continuous.continuousOn hθ hc0 (fun t z ↦ ftilde₁_apply t₁ t z)
    (fun t ht z hz ↦ ftilde₁_eq t₁ ht.1 (hθ t ht) hz)
  rw [K₁_apply, h]; simp only [theta₂_apply, Complex.ofReal_add, Complex.ofReal_pow]
  rw [add_comm ((T : ℂ) ^ 2) (t₁ : ℂ)]

/-- Literal printed closed-form expression for `K₁` with the reversed Christoffel–Darboux
numerator sign. -/
noncomputable def K₁Literal (t₁ T z₁ z₂ : ℝ) : ℂ :=
  ((z₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 2 T z₂ -
    (z₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 1 T z₂) /
    ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
  (2 * (t₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 1 T z₂) /
    (((t₁ : ℂ) + (T : ℂ) ^ 2) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ))

theorem K₁Literal_def (t₁ T z₁ z₂ : ℝ) :
    K₁Literal t₁ T z₁ z₂ =
      ((z₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 2 T z₂ -
        (z₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 1 T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
      (2 * (t₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 1 T z₂) /
        (((t₁ : ℂ) + (T : ℂ) ^ 2) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by simp [K₁Literal]

@[simp] theorem K₁Literal_apply (t₁ T z₁ z₂ : ℝ) :
    K₁Literal t₁ T z₁ z₂ =
      ((z₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 2 T z₂ -
        (z₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 1 T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
      (2 * (t₁ : ℂ) * slepianEigenfn 1 T z₁ * slepianEigenfn 1 T z₂) /
        (((t₁ : ℂ) + (T : ℂ) ^ 2) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by simp [K₁Literal]

/-- Case-1 discrepancy disproof: the literal printed closed form `K₁Literal` has the opposite
sign on its main Christoffel–Darboux term (`t₁ = 0, T = 1`). -/
theorem K₁_literal_sign_false :
    ¬ (∀ (t₁ T z₁ z₂ : ℝ), 0 < T → (∀ x ∈ Set.Ioc 0 T, theta₂ t₁ x ≠ 0) →
      z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₁ t₁ T z₁ z₂ = K₁Literal t₁ T z₁ z₂) := by
  intro h
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_besselEigenfn_pos 2
  have hθ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, theta₂ 0 x ≠ 0 := fun x hx ↦ by
    simp only [theta₂_apply, add_zero]; exact pow_ne_zero 2 hx.1.ne'
  have hdiff : ((δ : ℂ) ^ 2 - ((δ / 2 : ℝ) : ℂ) ^ 2) ≠ 0 := by
    have hr : δ ^ 2 - (δ / 2) ^ 2 ≠ 0 := by nlinarith
    exact fun hc ↦ hr (Complex.ofReal_injective (by simpa using hc))
  have heq := h 0 1 δ (δ / 2) zero_lt_one hθ hδ.ne' (half_pos hδ).ne' hdiff
  rw [K₁_closedForm 0 zero_lt_one hθ hδ.ne' (half_pos hδ).ne' hdiff, K₁Literal_apply] at heq
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, add_zero] at heq
  have hsk := slepianKernel_succ_closedForm 1 zero_le_one hδ.ne' (half_pos hδ).ne' hdiff
  have hre_pos : 0 < (slepianKernel 2 1 δ (δ / 2)).re :=
    slepianKernel_re_pos hδ (half_pos hδ) fun x hx ↦
      ⟨hpos x δ hx.1 hx.2 hδ le_rfl, hpos x (δ / 2) hx.1 hx.2 (half_pos hδ) (half_le_self hδ.le)⟩
  have hk_ne : slepianKernel 2 1 δ (δ / 2) ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
  have h2 : 2 * slepianKernel 2 1 δ (δ / 2) = 0 := by
    have hneg : slepianKernel 2 1 δ (δ / 2) = -slepianKernel 2 1 δ (δ / 2) := by
      rw [hsk]; convert heq using 1; ring
    linear_combination hneg
  exact hk_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Leading divergence coefficient `a₂(z) = 1`. -/
noncomputable def ex1a₂ (_z : ℝ) : ℂ := 1
theorem ex1a₂_def : ex1a₂ = fun _ : ℝ ↦ (1 : ℂ) := by ext; simp [ex1a₂]
@[simp] theorem ex1a₂_apply (z : ℝ) : ex1a₂ z = 1 := by simp [ex1a₂]

/-- Middle divergence coefficient `a₁(z)` for the first deformed Bessel differential operator. -/
noncomputable def ex1a₁ (G T t₁ : ℂ) (z : ℝ) : ℂ :=
  2 * T ^ 2 * (z : ℂ) ^ 2 + (4 * G ^ 2 * t₁ + 1) / 2 + 15 * G ^ 2 / (2 * (z : ℂ) ^ 2)

theorem ex1a₁_def (G T t₁ : ℂ) :
    ex1a₁ G T t₁ = fun z : ℝ ↦
      2 * T ^ 2 * (z : ℂ) ^ 2 + (4 * G ^ 2 * t₁ + 1) / 2 + 15 * G ^ 2 / (2 * (z : ℂ) ^ 2) := by
  ext z; simp [ex1a₁]

@[simp] theorem ex1a₁_apply (G T t₁ : ℂ) (z : ℝ) :
    ex1a₁ G T t₁ z =
      2 * T ^ 2 * (z : ℂ) ^ 2 + (4 * G ^ 2 * t₁ + 1) / 2 + 15 * G ^ 2 / (2 * (z : ℂ) ^ 2) := by
  simp [ex1a₁]

/-- Zero-order divergence coefficient `a₀(z)` for the first deformed Bessel operator. -/
noncomputable def ex1a₀ (G T t₁ : ℂ) (z : ℝ) : ℂ :=
  T ^ 4 * (z : ℂ) ^ 4 + (4 * G ^ 2 * t₁ + 9) * T ^ 2 * (z : ℂ) ^ 2 / 2 -
    (4 * G ^ 4 * t₁ - 15 * G ^ 2) / (8 * (z : ℂ) ^ 2) - 135 * G ^ 4 / (16 * (z : ℂ) ^ 4)

theorem ex1a₀_def (G T t₁ : ℂ) :
    ex1a₀ G T t₁ = fun z : ℝ ↦
      T ^ 4 * (z : ℂ) ^ 4 + (4 * G ^ 2 * t₁ + 9) * T ^ 2 * (z : ℂ) ^ 2 / 2 -
        (4 * G ^ 4 * t₁ - 15 * G ^ 2) / (8 * (z : ℂ) ^ 2) - 135 * G ^ 4 / (16 * (z : ℂ) ^ 4) := by
  ext z; simp [ex1a₀]

@[simp] theorem ex1a₀_apply (G T t₁ : ℂ) (z : ℝ) :
    ex1a₀ G T t₁ z =
      T ^ 4 * (z : ℂ) ^ 4 + (4 * G ^ 2 * t₁ + 9) * T ^ 2 * (z : ℂ) ^ 2 / 2 -
        (4 * G ^ 4 * t₁ - 15 * G ^ 2) / (8 * (z : ℂ) ^ 2) - 135 * G ^ 4 / (16 * (z : ℂ) ^ 4) := by
  simp [ex1a₀]

/-- Coefficient family `k ↦ a_k(z)` (`k = 0, 1, 2`) for the first divergence operator. -/
noncomputable def ex1DivCoeffs (G T t₁ : ℂ) : ℕ → ℝ → ℂ
  | 0, z => ex1a₀ G T t₁ z | 1, z => ex1a₁ G T t₁ z | 2, z => ex1a₂ z | _ + 3, _ => 0

theorem ex1DivCoeffs_def (G T t₁ : ℂ) :
    ex1DivCoeffs G T t₁ = fun k z ↦ match k with
      | 0 => ex1a₀ G T t₁ z | 1 => ex1a₁ G T t₁ z | 2 => ex1a₂ z | _ + 3 => 0 := by
  ext k z; rcases k with _ | _ | _ | k <;> simp [ex1DivCoeffs]

@[simp] theorem ex1DivCoeffs_zero (G T t₁ : ℂ) (z : ℝ) :
    ex1DivCoeffs G T t₁ 0 z = ex1a₀ G T t₁ z := by simp [ex1DivCoeffs]
@[simp] theorem ex1DivCoeffs_one (G T t₁ : ℂ) (z : ℝ) :
    ex1DivCoeffs G T t₁ 1 z = ex1a₁ G T t₁ z := by simp [ex1DivCoeffs]
@[simp] theorem ex1DivCoeffs_two (G T t₁ : ℂ) (z : ℝ) :
    ex1DivCoeffs G T t₁ 2 z = ex1a₂ z := by simp [ex1DivCoeffs]

/-- Evenness of `ex1DivCoeffs` in `z`. -/
theorem ex1DivCoeffs_even (G T t₁ : ℂ) (k : ℕ) (z : ℝ) :
    ex1DivCoeffs G T t₁ k (-z) = ex1DivCoeffs G T t₁ k z := by
  rcases k with _ | _ | _ | k <;> simp [ex1DivCoeffs, ex1a₀, ex1a₁, ex1a₂]; ring

private theorem ex1DivLPolys_eval (G T t₁ : ℂ) :
    ∀ k ≤ 2, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G T t₁ 0 (t : ℂ) (ex1DivLPolys.getD k LPoly.zero) =
        (1 : ℂ) * (4 : ℂ) ^ (2 - k) * ex1DivCoeffs G T t₁ k t := by
  intro k hk t ht
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  interval_cases k <;>
    simp only [ex1DivLPolys_def, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, LPoly.eval_cons, LPoly.eval_nil,
      LKey.eval_apply, Mono4.eval_apply, ex1DivCoeffs_zero, ex1DivCoeffs_one, ex1DivCoeffs_two,
      ex1a₀_apply, ex1a₁_apply, ex1a₂_apply, one_mul, Int.cast_one]
  · rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl]
    simp only [zpow_neg, zpow_natCast]; field_simp [htC]; ring
  · rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl]
    simp only [zpow_neg, zpow_natCast, zpow_zero]; field_simp [htC]; ring
  · norm_num

private theorem ex1DivCoeffs_contDiffOn (G T t₁ : ℂ) :
    ∀ k ≤ 2, ContDiffOn ℝ ∞ (ex1DivCoeffs G T t₁ k) {0}ᶜ := fun k hk ↦
  contDiffOn_of_lpoly_eq (pow_ne_zero (2 - k) (by norm_num : (4 : ℂ) ≠ 0))
    fun t ht ↦ by simpa using ex1DivLPolys_eval G T t₁ k hk t ht

/-- Fourth-order divergence differential operator for the first deformed Bessel family. -/
noncomputable def ex1DivDiffOp (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  LOp.divOpEval G (ex1DivCoeffs G T t₁) 2 u z

theorem ex1DivDiffOp_def (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex1DivDiffOp G T t₁ u z = LOp.divOpEval G (ex1DivCoeffs G T t₁) 2 u z := by simp [ex1DivDiffOp]

@[simp] theorem ex1DivDiffOp_apply (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex1DivDiffOp G T t₁ u z = LOp.divOpEval G (ex1DivCoeffs G T t₁) 2 u z := by simp [ex1DivDiffOp]

/-- Polynomial-in-`𝔸_ν` form of the first commuting differential operator:
`𝔸₂² - (3/2) 𝔸₂ - (11/2) G² T² + 2 t₁ G² 𝔸₀`. -/
noncomputable def ex1NiceDiffOp (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (slepianDiffOp G T 2)^[2] u z - (3 / 2 : ℂ) * slepianDiffOp G T 2 u z -
    (11 * G ^ 2 * T ^ 2 / 2) * u z + 2 * t₁ * G ^ 2 * slepianDiffOp G T 0 u z

theorem ex1NiceDiffOp_def (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex1NiceDiffOp G T t₁ u z =
      (slepianDiffOp G T 2)^[2] u z - (3 / 2 : ℂ) * slepianDiffOp G T 2 u z -
        (11 * G ^ 2 * T ^ 2 / 2) * u z + 2 * t₁ * G ^ 2 * slepianDiffOp G T 0 u z := by
  simp [ex1NiceDiffOp]

@[simp] theorem ex1NiceDiffOp_apply (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex1NiceDiffOp G T t₁ u z =
      (slepianDiffOp G T 2)^[2] u z - (3 / 2 : ℂ) * slepianDiffOp G T 2 u z -
        (11 * G ^ 2 * T ^ 2 / 2) * u z + 2 * t₁ * G ^ 2 * slepianDiffOp G T 0 u z := by
  simp [ex1NiceDiffOp]

private theorem slepianPolyDiffOp_ex1Nice_eq (G T t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T t₁ 0 ex1NiceTerms u z = 16 * ex1NiceDiffOp G T t₁ u z := by
  rw [ex1NiceTerms_def, slepianPolyDiffOp_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, SPoly.eval_const,
    SPoly.eval_mono, Mono4.eval_apply,
    iterate_const_mul_op 4 (slepianDiffOp G T _) (slepianDiffOp_const_mul G T _)]
  simp only [ex1NiceDiffOp_apply, Function.iterate_zero, Function.iterate_one, id_eq, pow_zero,
    pow_one, mul_one, one_mul]; push_cast; ring

/-- Equivalence between `ex1DivDiffOp` and `ex1NiceDiffOp` on `{0}ᶜ` for all parameters
`G, T, t₁ : ℂ`. -/
theorem ex1DivDiffOp_eq_nice (G T t₁ : ℂ) {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0)
    (hu : ContDiffAt ℝ ∞ u z) :
    ex1DivDiffOp G T t₁ u z = ex1NiceDiffOp G T t₁ u z := by
  have heq := divOpEval_eq_slepianPolyDiffOp G T t₁ 0 2 ex1DivLPolys
    (by simp [ex1DivLPolys_def]) 1 ex1NiceTerms ex1DivLPolys_eq_nice (ex1DivCoeffs G T t₁)
    (ex1DivLPolys_eval G T t₁) hz hu
  rw [slepianPolyDiffOp_ex1Nice_eq, ← ex1DivDiffOp_apply] at heq
  exact mul_left_cancel₀ (by norm_num : (16 : ℂ) ≠ 0) (by linear_combination heq)

/-- Commutation of the first deformed Bessel integral operator with kernel `K₁` and the
fourth-order differential operator `ex1DivDiffOp = ex1NiceDiffOp` on `{0}ᶜ` and in
`L²([-G, G], dz)`. -/
theorem ex1_commutes {G T : ℝ} (hG : 0 < G) (hT : 0 < T) (t₁ : ℝ)
    (hθ : ∀ x ∈ Set.Icc 0 T, theta₂ t₁ x ≠ 0) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) (fun t ↦ K₁ t₁ T t z₂) z₁ =
        ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) (fun s ↦ K₁ t₁ T z₁ s) z₂) ∧
    (∀ (u : ℝ → ℂ) (z : ℝ), z ≠ 0 → ContDiffAt ℝ ∞ u z →
      ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) u z = ex1NiceDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) u z) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) (integralOpFun (K₁ t₁ T) G u) z₁ =
          integralOpFun (K₁ t₁ T) G (ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) u) z₁) ∧
      (∃ (hPu : MemLp (ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) u) 2 (intervalMeasure G))
         (hPTu : MemLp (ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ)
           (integralOpFun (K₁ t₁ T) G u)) 2 (intervalMeasure G))
         (hK : Continuous (Function.uncurry (K₁ t₁ T))),
         hPTu.toLp (ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) (integralOpFun (K₁ t₁ T) G u)) =
           integralOpOnIcc (K₁ t₁ T) hK G
             (hPu.toLp (ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) u)))) := by
  obtain ⟨hK_cont, hK_cd⟩ := K₁_continuous_and_smooth t₁ hT.le hθ
  have hθT : theta₂ t₁ T ≠ 0 := hθ T ⟨hT.le, le_rfl⟩
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hdenC : ((T : ℂ) * (t₁ : ℂ) + (T : ℂ) ^ 3) ≠ 0 := by
    have hθC : ((T : ℂ) ^ 2 + (t₁ : ℂ)) ≠ 0 := by
      simpa only [theta₂_apply, Complex.ofReal_add, Complex.ofReal_pow] using
        Complex.ofReal_ne_zero.mpr hθT
    rw [show (T : ℂ) * (t₁ : ℂ) + (T : ℂ) ^ 3 = (T : ℂ) * ((T : ℂ) ^ 2 + (t₁ : ℂ)) by ring]
    exact mul_ne_zero hTC hθC
  have hd : SPoly.eval (G : ℂ) (T : ℂ) (t₁ : ℂ) 0 dDenom₁ ≠ 0 := by
    simpa [dDenom₁_def, SPoly.eval_cons, SPoly.eval_nil, Mono4.eval_apply] using hdenC
  have hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₁ t₁ T z₁ z₂ = ((1 : ℤ) : ℂ) * slepianKernel 2 T z₁ z₂ +
        (SPoly.eval (G : ℂ) (T : ℂ) (t₁ : ℂ) 0 dDenom₁)⁻¹ *
          BivMod.eval (G : ℂ) (T : ℂ) (t₁ : ℂ) 0 (slepianEigenfn 1 T)
            (slepianEigenfn 2 T) ex1PertBiv z₁ z₂ := by
    intro z₁ z₂ hz₁ hz₂ hdiff
    rw [K₁_closedForm t₁ hT (fun x hx ↦ hθ x (Set.Ioc_subset_Icc_self hx)) hz₁ hz₂ hdiff,
      slepianKernel_succ_closedForm 1 hT.le hz₁ hz₂ hdiff]
    simp only [Int.cast_one, one_mul, dDenom₁_def, ex1PertBiv_def, SPoly.eval_cons,
      SPoly.eval_nil, Mono4.eval_apply, BivMod.eval_apply, BivLPoly.eval_cons, BivLPoly.eval_nil,
      BivKey.eval_apply, pow_zero, pow_one, zero_mul, add_zero, mul_one, one_mul,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr hz₁, Complex.ofReal_ne_zero.mpr hz₂, hTC, hdenC]; ring
  rcases slepianPolyComm_spec hG hT.le (t₁ : ℂ) 0 1 2 true rfl 1 dDenom₁ hd ex1PertBiv
    ex1NiceTerms ex1Nice_comm_zero hK_cont hK_cd hK_diff 2 ex1DivLPolys
    (by simp [ex1DivLPolys_def]) 1
    (by norm_num) ex1DivLPolys_eq_nice (ex1DivCoeffs (G : ℂ) (T : ℂ) (t₁ : ℂ))
    (ex1DivCoeffs_contDiffOn (G : ℂ) (T : ℂ) (t₁ : ℂ))
    (fun k hk t ht ↦ by simpa using ex1DivLPolys_eval (G : ℂ) (T : ℂ) (t₁ : ℂ) k hk t ht) with
    ⟨h1, _, h3⟩
  have hfun : ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) =
      LOp.divOpEval (G : ℂ) (ex1DivCoeffs (G : ℂ) (T : ℂ) (t₁ : ℂ)) 2 :=
    funext fun u ↦ funext (ex1DivDiffOp_apply _ _ _ u)
  refine ⟨by simpa only [hfun] using h1,
    fun u z hz hu ↦ ex1DivDiffOp_eq_nice (G : ℂ) (T : ℂ) (t₁ : ℂ) hz hu, fun u hu hv ↦ ?_⟩
  rcases h3 u hu hv with ⟨h3a, hPu, hPTu, h3b⟩
  simp only [hfun]; exact ⟨h3a, hPu, hPTu, hK_cont, h3b⟩

/-- Non-vacuity witness for `ex1_commutes` (`G = 1, T = 1, t₁ = 1`). -/
theorem ex1_nonvacuity :
    ∃ G T t₁ : ℝ, 0 < G ∧ 0 < T ∧ t₁ ≠ 0 ∧ (∀ x ∈ Set.Icc 0 T, theta₂ t₁ x ≠ 0) ∧
      (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
        ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) (fun t ↦ K₁ t₁ T t z₂) z₁ =
          ex1DivDiffOp (G : ℂ) (T : ℂ) (t₁ : ℂ) (fun s ↦ K₁ t₁ T z₁ s) z₂) := by
  have hθ : ∀ x ∈ Set.Icc (0 : ℝ) 1, theta₂ 1 x ≠ 0 := fun x _ ↦ by
    simp only [theta₂_apply]; positivity
  exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, one_ne_zero, hθ,
    (ex1_commutes zero_lt_one zero_lt_one 1 hθ).1⟩

/-! ### Part B: Second Darboux–Bessel Kernel, Notes, and Commuting Differential Operator -/

/-- Integral kernel `K₂(t₂, T; z₁, z₂) = ∫₀ᵀ \widetilde{f}_2(x, z₁) \widetilde{f}_2(x, z₂) dx`. -/
noncomputable def K₂ (t₂ T z₁ z₂ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, ftilde₂ t₂ x z₁ * ftilde₂ t₂ x z₂

theorem K₂_def (t₂ T z₁ z₂ : ℝ) :
    K₂ t₂ T z₁ z₂ = ∫ x in (0 : ℝ)..T, ftilde₂ t₂ x z₁ * ftilde₂ t₂ x z₂ := by simp [K₂]

@[simp] theorem K₂_apply (t₂ T z₁ z₂ : ℝ) :
    K₂ t₂ T z₁ z₂ = ∫ x in (0 : ℝ)..T, ftilde₂ t₂ x z₁ * ftilde₂ t₂ x z₂ := by simp [K₂]

/-- Continuity on `ℝ × ℝ` and `C^∞` smoothness on `{0}ᶜ × {0}ᶜ` for `K₂`. -/
theorem K₂_continuous_and_smooth (t₂ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hθ : ∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) :
    Continuous (Function.uncurry (K₂ t₂ T)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (K₂ t₂ T)) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  let R₂ : ℝ → ℝ → ℂ := fun x z ↦
    (((t₂ : ℂ) * (x : ℂ) * (z : ℂ)) / (redTheta₃ t₂ x : ℂ)) *
        besselJReducedFactor 2 ((x * z : ℝ) : ℂ) -
      (((x : ℂ) * (z : ℂ)) ^ 3 / 8) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ)
  refine contDiffOn_bivEigenfnKernel hT (φ := ftilde₂ t₂) (R := R₂) (K := K₂ t₂ T)
    ?_ ?_ (K₂_apply t₂ T)
  · intro x hx z; by_cases hz : z = 0
    · subst hz; simp [ftilde₂_apply]
    · exact ftilde₂_eq_reduced t₂ hx.1
        ((theta₃_ne_zero_iff t₂ hx.1).mpr (hθ x (Set.Ioc_subset_Icc_self hx))) hz
  · have hnum : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (t₂ : ℂ) * (q.1 : ℂ) * (q.2 : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
    have hth_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (redTheta₃ t₂ q.1 : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_redTheta₃ t₂).comp contDiff_fst)).contDiffOn
    have hth_ne : ∀ q ∈ (Set.uIcc 0 T ×ˢ Set.univ : Set (ℝ × ℝ)),
        (redTheta₃ t₂ q.1 : ℂ) ≠ 0 :=
      fun q hq ↦ Complex.ofReal_ne_zero.mpr (hθ q.1 (Set.uIcc_of_le hT ▸ hq.1))
    have hq1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦
        ((t₂ : ℂ) * (q.1 : ℂ) * (q.2 : ℂ)) / (redTheta₃ t₂ q.1 : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      (hnum.mul (hth_cd.inv hth_ne)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm
    have hxz : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 * q.2) := contDiff_fst.mul contDiff_snd
    have hcu : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ ((q.1 : ℂ) * (q.2 : ℂ)) ^ 3 / 8)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).pow 3).div_const 8).contDiffOn
    exact (hq1.mul ((contDiff_besselJReducedFactor_real 2).comp hxz).contDiffOn).sub
      (hcu.mul ((contDiff_besselJReducedFactor_real 3).comp hxz).contDiffOn)

/-- Repaired Christoffel–Darboux closed form for `K₂(t₂, T; z₁, z₂)`. -/
theorem K₂_closedForm (t₂ : ℝ) {T z₁ z₂ : ℝ} (hT : 0 < T)
    (hθ : ∀ x ∈ Set.Ioc 0 T, redTheta₃ t₂ x ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₂ t₂ T z₁ z₂ = slepianKernel 3 T z₁ z₂ +
      (16 * (t₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
        ((3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ)) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by
  have hc0 : (4 * (t₂ : ℂ) = 0 ∨ redTheta₃ t₂ 0 ≠ 0) :=
    (eq_or_ne t₂ 0).elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr (by simpa [redTheta₃_apply])
  have h := besselDarboux_kernel_closedForm (n := 2) (by omega) (U := V₂ 0)
    (φ₀ := fun t ↦ theta₃ t₂ t / theta₂ 0 t) (denom := redTheta₃ t₂) (cNum := 4 * (t₂ : ℂ))
    (ft := ftilde₂ t₂) hT hz₁ hz₂ hdiff
    (fun t ht ↦ ((contDiffAt_theta₃ t₂ ht.1).div (contDiff_theta₂ 0).contDiffAt
      (by simp only [theta₂_apply]; positivity [ht.1.ne'])).of_le (by norm_num))
    (fun t ht ↦ div_ne_zero ((theta₃_ne_zero_iff t₂ ht.1).mpr (hθ t ⟨ht.1, ht.2.le⟩))
      (by simp only [theta₂_apply]; positivity [ht.1.ne']))
    (fun t ht ↦ schrodingerOp_V₂_zeroMode t₂ ht.1)
    (fun t ht z hz ↦ by
      rw [schrodingerOpℂ_congr (V₂_zero ht.1) EventuallyEq.rfl]
      exact schrodingerOpℂ_slepianEigenfn 2 ht.1 hz)
    (contDiff_redTheta₃ t₂).continuous.continuousOn hθ hc0 (fun t z ↦ ftilde₂_apply t₂ t z)
    (fun t ht z hz ↦ ftilde₂_eq t₂ ht.1 ((theta₃_ne_zero_iff t₂ ht.1).mpr (hθ t ht)) hz)
  rw [K₂_apply, h, slepianKernel_succ_closedForm 2 hT.le hz₁ hz₂ hdiff]
  have hdenR : (redTheta₃ t₂ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hθ T ⟨hT, le_rfl⟩)
  have hden4 : 3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ) ≠ 0 := by
    rw [show 3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ) = 4 * (redTheta₃ t₂ T : ℂ) by
      simp [redTheta₃_apply]; ring]
    exact mul_ne_zero (by norm_num) hdenR
  rw [show (redTheta₃ t₂ T : ℂ) = (3 / 4 : ℂ) * (T : ℂ) ^ 4 + (t₂ : ℂ) by
    simp [redTheta₃_apply]] at hdenR ⊢
  field_simp [hdenR, hden4, Complex.ofReal_ne_zero.mpr hT.ne',
    Complex.ofReal_ne_zero.mpr hz₁, Complex.ofReal_ne_zero.mpr hz₂]; ring

/-- Monic-parameter closed form for `K₂(t₂, T; z₁, z₂)` in `t̃₂ = (4/3) t₂`. -/
theorem K₂_monic_closedForm {t₂ ttilde₂ : ℝ} (htilde : ttilde₂ = (4 / 3 : ℝ) * t₂)
    {T z₁ z₂ : ℝ} (hT : 0 < T) (hθ : ∀ x ∈ Set.Ioc 0 T, redTheta₃ t₂ x ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₂ t₂ T z₁ z₂ = slepianKernel 3 T z₁ z₂ +
      (4 * (ttilde₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
        (((ttilde₂ : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by
  rw [K₂_closedForm t₂ hT hθ hz₁ hz₂ hdiff]
  have httC : (ttilde₂ : ℂ) = (4 / 3 : ℂ) * (t₂ : ℂ) := by rw [htilde]; push_cast; rfl
  have hdenR : (redTheta₃ t₂ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hθ T ⟨hT, le_rfl⟩)
  have hden4 : 3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ) ≠ 0 := by
    rw [show 3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ) = 4 * (redTheta₃ t₂ T : ℂ) by
      simp [redTheta₃_apply]; ring]
    exact mul_ne_zero (by norm_num) hdenR
  have hdenM : (ttilde₂ : ℂ) + (T : ℂ) ^ 4 ≠ 0 := by
    rw [show (ttilde₂ : ℂ) + (T : ℂ) ^ 4 = (4 / 3 : ℂ) * (redTheta₃ t₂ T : ℂ) by
      rw [httC]; simp [redTheta₃_apply]; ring]
    exact mul_ne_zero (by norm_num) hdenR
  congr 1
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hden4 hTC) hz₁C) hz₂C)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hdenM hTC) hz₁C) hz₂C), httC]
  ring

/-- Literal printed closed-form expression for `K₂` with reversed Christoffel–Darboux sign and
minus sign on the rank-one perturbation term. -/
noncomputable def K₂Literal (t₂ T z₁ z₂ : ℝ) : ℂ :=
  ((z₁ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 3 T z₂ -
    (z₂ : ℂ) * slepianEigenfn 3 T z₁ * slepianEigenfn 2 T z₂) /
    ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
  (4 * (t₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
    (((t₂ : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ))

theorem K₂Literal_def (t₂ T z₁ z₂ : ℝ) :
    K₂Literal t₂ T z₁ z₂ =
      ((z₁ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 3 T z₂ -
        (z₂ : ℂ) * slepianEigenfn 3 T z₁ * slepianEigenfn 2 T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
      (4 * (t₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
        (((t₂ : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by simp [K₂Literal]

@[simp] theorem K₂Literal_apply (t₂ T z₁ z₂ : ℝ) :
    K₂Literal t₂ T z₁ z₂ =
      ((z₁ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 3 T z₂ -
        (z₂ : ℂ) * slepianEigenfn 3 T z₁ * slepianEigenfn 2 T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
      (4 * (t₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
        (((t₂ : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by simp [K₂Literal]

private theorem exists_small_pair_pos23 :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ 0 < z₂ ∧ (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 ∧
      0 < besselEigenfn 2 1 z₁ ∧ 0 < besselEigenfn 2 1 z₂ ∧ 0 < (slepianKernel 3 1 z₁ z₂).re := by
  obtain ⟨δ₂, hδ₂, hpos₂⟩ := exists_pos_besselEigenfn_pos 2
  obtain ⟨δ₃, hδ₃, hpos₃⟩ := exists_pos_besselEigenfn_pos 3
  let δ := min δ₂ δ₃
  have hδ : 0 < δ := lt_min hδ₂ hδ₃
  refine ⟨δ, δ / 2, hδ, half_pos hδ, ?_,
    hpos₂ 1 δ zero_lt_one le_rfl hδ (min_le_left _ _),
    hpos₂ 1 (δ / 2) zero_lt_one le_rfl (half_pos hδ) ((half_le_self hδ.le).trans (min_le_left _ _)),
    slepianKernel_re_pos hδ (half_pos hδ) fun x hx ↦
      ⟨hpos₃ x δ hx.1 hx.2 hδ (min_le_right _ _),
       hpos₃ x (δ / 2) hx.1 hx.2 (half_pos hδ) ((half_le_self hδ.le).trans (min_le_right _ _))⟩⟩
  have hr : δ ^ 2 - (δ / 2) ^ 2 ≠ 0 := by nlinarith
  exact fun hc ↦ hr (Complex.ofReal_injective (by simpa using hc))

/-- Case-1 discrepancy disproof: the literal printed closed form `K₂Literal` fails
(`t₂ = 1, T = 1`). -/
theorem K₂_literal_sign_false :
    ¬ (∀ (t₂ T z₁ z₂ : ℝ), 0 < T → (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) →
      z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₂ t₂ T z₁ z₂ = K₂Literal t₂ T z₁ z₂) := by
  intro h
  obtain ⟨z₁, z₂, hz₁, hz₂, hdiff, hb₁, hb₂, hS⟩ := exists_small_pair_pos23
  have hθ : ∀ x ∈ Set.Icc (0 : ℝ) 1, redTheta₃ 1 x ≠ 0 := fun x _ ↦ by
    simp only [redTheta₃_apply]; positivity
  have heq := h 1 1 z₁ z₂ zero_lt_one hθ hz₁.ne' hz₂.ne' hdiff
  rw [K₂_closedForm 1 zero_lt_one (fun x hx ↦ hθ x (Set.Ioc_subset_Icc_self hx))
      hz₁.ne' hz₂.ne' hdiff, K₂Literal_apply,
    show ((z₁ : ℂ) * slepianEigenfn 2 1 z₁ * slepianEigenfn 3 1 z₂ -
        (z₂ : ℂ) * slepianEigenfn 3 1 z₁ * slepianEigenfn 2 1 z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) = -slepianKernel 3 1 z₁ z₂ by
      rw [slepianKernel_succ_closedForm 2 zero_le_one hz₁.ne' hz₂.ne' hdiff]; ring,
    slepianEigenfn_eq_besselEigenfn 2 zero_le_one hz₁.le,
    slepianEigenfn_eq_besselEigenfn 2 zero_le_one hz₂.le] at heq
  simp only [Nat.cast_ofNat] at heq
  have hre := congrArg Complex.re heq
  have hR₁ : (16 * ((1 : ℝ) : ℂ) * (besselEigenfn 2 1 z₁ : ℂ) * (besselEigenfn 2 1 z₂ : ℂ)) /
      ((3 * ((1 : ℝ) : ℂ) ^ 4 + 4 * ((1 : ℝ) : ℂ)) * ((1 : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) =
      (((16 * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) / (7 * z₁ * z₂) : ℝ) : ℂ) := by
    push_cast; norm_num
  have hR₂ : (4 * ((1 : ℝ) : ℂ) * (besselEigenfn 2 1 z₁ : ℂ) * (besselEigenfn 2 1 z₂ : ℂ)) /
      ((((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) ^ 4) * ((1 : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) =
      (((4 * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) / (2 * z₁ * z₂) : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [hR₁, hR₂] at hre
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre
  have hp₁ : 0 < (16 * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) / (7 * z₁ * z₂) := by
    positivity
  have hp₂ : 0 < (4 * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) / (2 * z₁ * z₂) := by
    positivity
  linarith

private theorem K₂_minus_sign_false_aux {α : ℝ} (hα : 0 < α) :
    ¬ (∀ (t₂ T z₁ z₂ : ℝ), 0 < T → (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) →
      z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      let c := α * t₂
      K₂ t₂ T z₁ z₂ = slepianKernel 3 T z₁ z₂ -
        (4 * (c : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
          (((c : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ))) := by
  intro h
  obtain ⟨z₁, z₂, hz₁, hz₂, hdiff, hb₁, hb₂, _⟩ := exists_small_pair_pos23
  have hθ : ∀ x ∈ Set.Icc (0 : ℝ) 1, redTheta₃ 1 x ≠ 0 := fun x _ ↦ by
    simp only [redTheta₃_apply]; positivity
  have heq := h 1 1 z₁ z₂ zero_lt_one hθ hz₁.ne' hz₂.ne' hdiff
  dsimp only at heq
  rw [K₂_closedForm 1 zero_lt_one (fun x hx ↦ hθ x (Set.Ioc_subset_Icc_self hx))
      hz₁.ne' hz₂.ne' hdiff,
    slepianEigenfn_eq_besselEigenfn 2 zero_le_one hz₁.le,
    slepianEigenfn_eq_besselEigenfn 2 zero_le_one hz₂.le] at heq
  simp only [Nat.cast_ofNat] at heq
  have hdiff_eq : (16 * ((1 : ℝ) : ℂ) * (besselEigenfn 2 1 z₁ : ℂ) * (besselEigenfn 2 1 z₂ : ℂ)) /
      ((3 * ((1 : ℝ) : ℂ) ^ 4 + 4 * ((1 : ℝ) : ℂ)) * ((1 : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) =
      -(4 * ((α * 1 : ℝ) : ℂ) * (besselEigenfn 2 1 z₁ : ℂ) * (besselEigenfn 2 1 z₂ : ℂ)) /
        ((((α * 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) ^ 4) * ((1 : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) := by
    linear_combination heq
  have hR₁ : (16 * ((1 : ℝ) : ℂ) * (besselEigenfn 2 1 z₁ : ℂ) * (besselEigenfn 2 1 z₂ : ℂ)) /
      ((3 * ((1 : ℝ) : ℂ) ^ 4 + 4 * ((1 : ℝ) : ℂ)) * ((1 : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) =
      (((16 * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) / (7 * z₁ * z₂) : ℝ) : ℂ) := by
    push_cast; norm_num
  have hR₂ : -(4 * ((α * 1 : ℝ) : ℂ) * (besselEigenfn 2 1 z₁ : ℂ) * (besselEigenfn 2 1 z₂ : ℂ)) /
      ((((α * 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) ^ 4) * ((1 : ℝ) : ℂ) * (z₁ : ℂ) * (z₂ : ℂ)) =
      (((-(4 * α * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) /
        ((α + 1) * z₁ * z₂)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hR₁, hR₂] at hdiff_eq
  have hre := Complex.ofReal_injective hdiff_eq
  rw [neg_div] at hre
  have hp₁ : 0 < (16 * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) / (7 * z₁ * z₂) := by
    positivity
  have hp₂ : 0 < (4 * α * besselEigenfn 2 1 z₁ * besselEigenfn 2 1 z₂) /
      ((α + 1) * z₁ * z₂) := by positivity
  linarith

/-- Case-1 discrepancy disproof: even after correcting the main Christoffel–Darboux sign, the minus
sign on the perturbation term of `K₂` is false for both `c = t₂` and `c = (4/3) t₂`. -/
theorem K₂_minus_sign_false :
    (¬ ∀ (t₂ T z₁ z₂ : ℝ), 0 < T → (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) →
      z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₂ t₂ T z₁ z₂ = slepianKernel 3 T z₁ z₂ -
        (4 * (t₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
          (((t₂ : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ))) ∧
    (¬ ∀ (t₂ T z₁ z₂ : ℝ), 0 < T → (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) →
      z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      let ttilde₂ := (4 / 3 : ℝ) * t₂
      K₂ t₂ T z₁ z₂ = slepianKernel 3 T z₁ z₂ -
        (4 * (ttilde₂ : ℂ) * slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂) /
          (((ttilde₂ : ℂ) + (T : ℂ) ^ 4) * (T : ℂ) * (z₁ : ℂ) * (z₂ : ℂ))) :=
  ⟨by simpa only [one_mul] using K₂_minus_sign_false_aux zero_lt_one,
   K₂_minus_sign_false_aux (by norm_num)⟩

/-- Coefficient family `k ↦ a_k(z)` (`k = 0..3`) for the second divergence operator. -/
noncomputable def ex2DivCoeffs (G T t₂ : ℂ) (k : ℕ) (z : ℝ) : ℂ :=
  if k ≤ 3 then ((4 : ℂ) ^ (3 - k))⁻¹ * LPoly.eval G T t₂ 0 (z : ℂ) (ex2DivLPolys.getD k LPoly.zero)
  else 0

theorem ex2DivCoeffs_def (G T t₂ : ℂ) :
    ex2DivCoeffs G T t₂ = fun (k : ℕ) (z : ℝ) ↦
      if k ≤ 3 then
        ((4 : ℂ) ^ (3 - k))⁻¹ * LPoly.eval G T t₂ 0 (z : ℂ) (ex2DivLPolys.getD k LPoly.zero)
      else 0 := by ext k z; simp [ex2DivCoeffs]

@[simp] theorem ex2DivCoeffs_apply (G T t₂ : ℂ) (k : ℕ) (z : ℝ) :
    ex2DivCoeffs G T t₂ k z =
      if k ≤ 3 then
        ((4 : ℂ) ^ (3 - k))⁻¹ * LPoly.eval G T t₂ 0 (z : ℂ) (ex2DivLPolys.getD k LPoly.zero)
      else 0 := by simp [ex2DivCoeffs]

/-- Monic normalization `a₃(z) = 1`. -/
theorem ex2DivCoeffs_three (G T t₂ : ℂ) (z : ℝ) : ex2DivCoeffs G T t₂ 3 z = 1 := by
  simp [ex2DivCoeffs, ex2DivLPolys_def]

/-- Evenness of `ex2DivCoeffs` in `z`. -/
theorem ex2DivCoeffs_even (G T t₂ : ℂ) (k : ℕ) (z : ℝ) :
    ex2DivCoeffs G T t₂ k (-z) = ex2DivCoeffs G T t₂ k z := by
  by_cases hk : k ≤ 3
  · simp only [ex2DivCoeffs_apply, hk, ↓reduceIte]; congr 1
    exact lpoly_eval_even G T t₂ 0 (fun x hx ↦ (ex2DivLPolys_even_and_deg k hk x hx).1) z
  · simp [ex2DivCoeffs_apply, hk]

private theorem ex2DivLPolys_eval (G T t₂ : ℂ) :
    ∀ k ≤ 3, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G T t₂ 0 (t : ℂ) (ex2DivLPolys.getD k LPoly.zero) =
        (1 : ℂ) * (4 : ℂ) ^ (3 - k) * ex2DivCoeffs G T t₂ k t := by
  intro k hk t _; simp only [ex2DivCoeffs_apply, hk, ↓reduceIte, one_mul]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ (by norm_num))]

private theorem ex2DivCoeffs_contDiffOn (G T t₂ : ℂ) :
    ∀ k ≤ 3, ContDiffOn ℝ ∞ (ex2DivCoeffs G T t₂ k) {0}ᶜ := fun k hk ↦
  contDiffOn_of_lpoly_eq (pow_ne_zero (3 - k) (by norm_num : (4 : ℂ) ≠ 0))
    fun t ht ↦ by rw [ex2DivLPolys_eval G T t₂ k hk t ht, one_mul]

/-- Sixth-order divergence differential operator for the second deformed Bessel family. -/
noncomputable def ex2DivDiffOp (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  LOp.divOpEval G (ex2DivCoeffs G T t₂) 3 u z

theorem ex2DivDiffOp_def (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2DivDiffOp G T t₂ u z = LOp.divOpEval G (ex2DivCoeffs G T t₂) 3 u z := by simp [ex2DivDiffOp]

@[simp] theorem ex2DivDiffOp_apply (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2DivDiffOp G T t₂ u z = LOp.divOpEval G (ex2DivCoeffs G T t₂) 3 u z := by simp [ex2DivDiffOp]

/-- Repaired polynomial-in-`𝔸_ν` form of the second commuting differential operator:
`𝔸₃³ - (29/4) 𝔸₃² + ((195 - 256 G² T²)/16) 𝔸₃ + (435/8) G² T² + 4 G⁴ t₂ 𝔸₁`. -/
noncomputable def ex2NiceDiffOp (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
    ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
    (435 * G ^ 2 * T ^ 2 / 8) * u z + 4 * G ^ 4 * t₂ * slepianDiffOp G T 1 u z

theorem ex2NiceDiffOp_def (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2NiceDiffOp G T t₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 4 * G ^ 4 * t₂ * slepianDiffOp G T 1 u z := by
  simp [ex2NiceDiffOp]

@[simp] theorem ex2NiceDiffOp_apply (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2NiceDiffOp G T t₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 4 * G ^ 4 * t₂ * slepianDiffOp G T 1 u z := by
  simp [ex2NiceDiffOp]

/-- Monic-parameter rewriting of `ex2NiceDiffOp` (`+ 4 G⁴ t₂ 𝔸₁ = + 3 G⁴ t̃₂ 𝔸₁`). -/
theorem ex2NiceDiffOp_monic_eq {G T t₂ ttilde₂ : ℂ} (htilde : ttilde₂ = (4 / 3 : ℂ) * t₂)
    (u : ℝ → ℂ) (z : ℝ) :
    ex2NiceDiffOp G T t₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 4 * ttilde₂ * slepianDiffOp G T 1 u z := by
  simp only [ex2NiceDiffOp_apply, htilde]; ring

/-- Literal printed polynomial-in-`𝔸_ν` form for Example 2 with the erroneous `+ 3 G² t₂ 𝔸₁`
trailing term. -/
noncomputable def ex2PrintedNiceDiffOp (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
    ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
    (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 2 * t₂ * slepianDiffOp G T 1 u z

theorem ex2PrintedNiceDiffOp_def (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2PrintedNiceDiffOp G T t₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 2 * t₂ * slepianDiffOp G T 1 u z := by
  simp [ex2PrintedNiceDiffOp]

@[simp] theorem ex2PrintedNiceDiffOp_apply (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2PrintedNiceDiffOp G T t₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 2 * t₂ * slepianDiffOp G T 1 u z := by
  simp [ex2PrintedNiceDiffOp]

/-- Monic variant of the literal printed operator for Example 2 with `+ 3 G² t̃₂ 𝔸₁`. -/
noncomputable def ex2PrintedMonicNiceDiffOp (G T ttilde₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
    ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
    (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 2 * ttilde₂ * slepianDiffOp G T 1 u z

theorem ex2PrintedMonicNiceDiffOp_def (G T ttilde₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2PrintedMonicNiceDiffOp G T ttilde₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 2 * ttilde₂ * slepianDiffOp G T 1 u z := by
  simp [ex2PrintedMonicNiceDiffOp]

@[simp] theorem ex2PrintedMonicNiceDiffOp_apply (G T ttilde₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex2PrintedMonicNiceDiffOp G T ttilde₂ u z =
      (slepianDiffOp G T 3)^[3] u z - (29 / 4 : ℂ) * (slepianDiffOp G T 3)^[2] u z +
        ((195 - 256 * G ^ 2 * T ^ 2) / 16) * slepianDiffOp G T 3 u z +
        (435 * G ^ 2 * T ^ 2 / 8) * u z + 3 * G ^ 2 * ttilde₂ * slepianDiffOp G T 1 u z := by
  simp [ex2PrintedMonicNiceDiffOp]

private theorem slepianPolyDiffOp_ex2Nice_eq (G T t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T t₂ 0 ex2NiceTerms u z = 64 * ex2NiceDiffOp G T t₂ u z := by
  rw [ex2NiceTerms_def, slepianPolyDiffOp_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, SPoly.eval_const,
    SPoly.eval_mono, Mono4.eval_apply,
    iterate_const_mul_op 4 (slepianDiffOp G T _) (slepianDiffOp_const_mul G T _)]
  simp only [ex2NiceDiffOp_apply, Function.iterate_zero, Function.iterate_one, id_eq, pow_zero,
    pow_one, mul_one, one_mul]; push_cast; ring

/-- Equivalence between `ex2DivDiffOp` and `ex2NiceDiffOp` on `{0}ᶜ` for all parameters
`G, T, t₂ : ℂ`. -/
theorem ex2DivDiffOp_eq_nice (G T t₂ : ℂ) {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0)
    (hu : ContDiffAt ℝ ∞ u z) :
    ex2DivDiffOp G T t₂ u z = ex2NiceDiffOp G T t₂ u z := by
  have heq := divOpEval_eq_slepianPolyDiffOp G T t₂ 0 3 ex2DivLPolys
    (by simp [ex2DivLPolys_def]) 1 ex2NiceTerms ex2DivLPolys_eq_nice (ex2DivCoeffs G T t₂)
    (ex2DivLPolys_eval G T t₂) hz hu
  rw [slepianPolyDiffOp_ex2Nice_eq, ← ex2DivDiffOp_apply] at heq
  exact mul_left_cancel₀ (by norm_num : (64 : ℂ) ≠ 0) (by linear_combination heq)

/-- Commutation of the second deformed Bessel integral operator with kernel `K₂` and the
sixth-order differential operator `ex2DivDiffOp = ex2NiceDiffOp` on `{0}ᶜ` and in
`L²([-G, G], dz)`. -/
theorem ex2_commutes {G T : ℝ} (hG : 0 < G) (hT : 0 < T) (t₂ : ℝ)
    (hθ : ∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (fun t ↦ K₂ t₂ T t z₂) z₁ =
        ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (fun s ↦ K₂ t₂ T z₁ s) z₂) ∧
    (∀ (u : ℝ → ℂ) (z : ℝ), z ≠ 0 → ContDiffAt ℝ ∞ u z →
      ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) u z = ex2NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) u z) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (integralOpFun (K₂ t₂ T) G u) z₁ =
          integralOpFun (K₂ t₂ T) G (ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) u) z₁) ∧
      (∃ (hPu : MemLp (ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) u) 2 (intervalMeasure G))
         (hPTu : MemLp (ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ)
           (integralOpFun (K₂ t₂ T) G u)) 2 (intervalMeasure G))
         (hK : Continuous (Function.uncurry (K₂ t₂ T))),
         hPTu.toLp (ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (integralOpFun (K₂ t₂ T) G u)) =
           integralOpOnIcc (K₂ t₂ T) hK G
             (hPu.toLp (ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) u)))) := by
  obtain ⟨hK_cont, hK_cd⟩ := K₂_continuous_and_smooth t₂ hT.le hθ
  have hθT : redTheta₃ t₂ T ≠ 0 := hθ T ⟨hT.le, le_rfl⟩
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hdenC : (4 * ((T : ℂ) * (t₂ : ℂ)) + 3 * (T : ℂ) ^ 5) ≠ 0 := by
    have hθC : (4 * (redTheta₃ t₂ T : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hθT)
    rw [show 4 * ((T : ℂ) * (t₂ : ℂ)) + 3 * (T : ℂ) ^ 5 =
      (T : ℂ) * (4 * (redTheta₃ t₂ T : ℂ)) by simp [redTheta₃_apply]; ring]
    exact mul_ne_zero hTC hθC
  have hd : SPoly.eval (G : ℂ) (T : ℂ) (t₂ : ℂ) 0 dDenom₂ ≠ 0 := by
    simpa [dDenom₂_def, SPoly.eval_cons, SPoly.eval_nil, Mono4.eval_apply] using hdenC
  have hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₂ t₂ T z₁ z₂ = ((1 : ℤ) : ℂ) * slepianKernel 3 T z₁ z₂ +
        (SPoly.eval (G : ℂ) (T : ℂ) (t₂ : ℂ) 0 dDenom₂)⁻¹ *
          BivMod.eval (G : ℂ) (T : ℂ) (t₂ : ℂ) 0 (slepianEigenfn 2 T)
            (slepianEigenfn 3 T) ex2PertBiv z₁ z₂ := by
    intro z₁ z₂ hz₁ hz₂ hdiff
    rw [K₂_closedForm t₂ hT (fun x hx ↦ hθ x (Set.Ioc_subset_Icc_self hx)) hz₁ hz₂ hdiff]
    simp only [Int.cast_one, one_mul, dDenom₂_def, ex2PertBiv_def, SPoly.eval_cons,
      SPoly.eval_nil, Mono4.eval_apply, BivMod.eval_apply, BivLPoly.eval_cons, BivLPoly.eval_nil,
      BivKey.eval_apply, pow_zero, pow_one, zero_mul, add_zero, mul_one, one_mul,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    field_simp [Complex.ofReal_ne_zero.mpr hz₁, Complex.ofReal_ne_zero.mpr hz₂, hTC, hdenC]; ring
  rcases slepianPolyComm_spec hG hT.le (t₂ : ℂ) 0 2 3 true rfl 1 dDenom₂ hd ex2PertBiv
    ex2NiceTerms ex2Nice_comm_zero hK_cont hK_cd hK_diff 3 ex2DivLPolys
    (by simp [ex2DivLPolys_def]) 1
    (by norm_num) ex2DivLPolys_eq_nice (ex2DivCoeffs (G : ℂ) (T : ℂ) (t₂ : ℂ))
    (ex2DivCoeffs_contDiffOn (G : ℂ) (T : ℂ) (t₂ : ℂ))
    (fun k hk t ht ↦ by simpa using ex2DivLPolys_eval (G : ℂ) (T : ℂ) (t₂ : ℂ) k hk t ht) with
    ⟨h1, _, h3⟩
  have hfun : ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) =
      LOp.divOpEval (G : ℂ) (ex2DivCoeffs (G : ℂ) (T : ℂ) (t₂ : ℂ)) 3 :=
    funext fun u ↦ funext (ex2DivDiffOp_apply _ _ _ u)
  refine ⟨by simpa only [hfun] using h1,
    fun u z hz hu ↦ ex2DivDiffOp_eq_nice (G : ℂ) (T : ℂ) (t₂ : ℂ) hz hu, fun u hu hv ↦ ?_⟩
  rcases h3 u hu hv with ⟨h3a, hPu, hPTu, h3b⟩
  simp only [hfun]; exact ⟨h3a, hPu, hPTu, hK_cont, h3b⟩

/-- Non-vacuity witness for `ex2_commutes` (`G = 1, T = 1, t₂ = 1`). -/
theorem ex2_nonvacuity :
    ∃ G T t₂ : ℝ, 0 < G ∧ 0 < T ∧ t₂ ≠ 0 ∧ (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) ∧
      (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
        ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (fun t ↦ K₂ t₂ T t z₂) z₁ =
          ex2DivDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (fun s ↦ K₂ t₂ T z₁ s) z₂) := by
  have hθ : ∀ x ∈ Set.Icc (0 : ℝ) 1, redTheta₃ 1 x ≠ 0 := fun x _ ↦ by
    simp only [redTheta₃_apply]; positivity
  exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, one_ne_zero, hθ,
    (ex2_commutes zero_lt_one zero_lt_one 1 hθ).1⟩

private theorem ex2_a1_not_comm_K2 :
    ¬ (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      slepianDiffOp 2 1 1 (fun t ↦ K₂ 1 1 t z₂) z₁ =
        slepianDiffOp 2 1 1 (fun s ↦ K₂ 1 1 z₁ s) z₂) := by
  intro h
  have hθ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, redTheta₃ 1 x ≠ 0 := fun x _ ↦ by
    simp only [redTheta₃_apply]; positivity
  have hd : SPoly.eval 2 1 1 0 dDenom₂ ≠ 0 := by simp [dDenom₂_def]; norm_num
  have hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K₂ 1 1 z₁ z₂ = ((1 : ℤ) : ℂ) * slepianKernel 3 1 z₁ z₂ +
        (SPoly.eval 2 1 1 0 dDenom₂)⁻¹ *
          BivMod.eval 2 1 1 0 (slepianEigenfn 2 1) (slepianEigenfn 3 1) ex2PertBiv z₁ z₂ := by
    intro z₁ z₂ hz₁ hz₂ hdiff
    rw [K₂_closedForm 1 zero_lt_one hθ hz₁ hz₂ hdiff]
    simp only [Int.cast_one, one_mul, dDenom₂_def, ex2PertBiv_def, SPoly.eval_cons,
      SPoly.eval_nil, Mono4.eval_apply, BivMod.eval_apply, BivLPoly.eval_cons, BivLPoly.eval_nil,
      BivKey.eval_apply, pow_zero, pow_one, zero_mul, add_zero, mul_one, one_mul,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    norm_num; field_simp [Complex.ofReal_ne_zero.mpr hz₁, Complex.ofReal_ne_zero.mpr hz₂]
  have hrel : ∀ z₁ : ℝ, 0 < z₁ → 6 * slepianEigenfn 3 1 z₁ = (z₁ : ℂ) * slepianEigenfn 2 1 z₁ := by
    intro z₁ hz₁
    have hpt : ∀ z₂ ∈ Set.Ioo (0 : ℝ) z₁,
        ((z₁ : ℂ) * slepianEigenfn 2 1 z₁ / 8) * besselJReducedFactor 3 (z₂ : ℂ) =
          (slepianEigenfn 3 1 z₁ / 4) * besselJReducedFactor 2 (z₂ : ℂ) := by
      intro z₂ hz₂
      have hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 := by
        have hr : z₁ ^ 2 - z₂ ^ 2 ≠ 0 := by nlinarith [hz₂.1, hz₂.2]
        exact fun hc ↦ hr (Complex.ofReal_injective (by simpa using hc))
      have hev := eval_slepianPolyComm 2 1 0 zero_le_one 2 3 true rfl 1 dDenom₂ hd ex2PertBiv
        [(SPoly.const 1, 1, 1)] hK_diff hz₁.ne' hz₂.1.ne' hdiff
      rw [ex2_a1_comm_eq, Complex.ofReal_one] at hev
      have hrhs : slepianPolyDiffOp 2 1 1 0 [(SPoly.const 1, 1, 1)] (fun t ↦ K₂ 1 1 t z₂) z₁ =
          slepianPolyDiffOp 2 1 1 0 [(SPoly.const 1, 1, 1)] (fun s ↦ K₂ 1 1 z₁ s) z₂ := by
        simp only [slepianPolyDiffOp_cons, slepianPolyDiffOp_nil, add_zero, SPoly.eval_const,
          Int.cast_one, one_mul, Function.iterate_one]
        rw [h z₁ z₂ hz₁.ne' hz₂.1.ne']
      rw [hrhs, sub_self, mul_zero] at hev
      simp only [BivMod.eval_apply, BivLPoly.eval_nil, BivLPoly.eval_cons, BivKey.eval_apply,
        Mono4.eval_apply, zero_mul, add_zero, zero_add,
        show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
        zpow_neg, zpow_natCast] at hev
      have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁.ne'
      have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂.1.ne'
      have hcross : (z₁ : ℂ) * slepianEigenfn 2 1 z₁ * slepianEigenfn 3 1 z₂ =
          (z₂ : ℂ) * slepianEigenfn 3 1 z₁ * slepianEigenfn 2 1 z₂ := by
        field_simp [hz₁C, hz₂C] at hev; linear_combination -hev / 384
      have hfac : ∀ k : ℕ, slepianEigenfn k 1 z₂ =
          (z₂ : ℂ) ^ (1 / 2 : ℂ) * ((z₂ : ℂ) / 2) ^ k * besselJReducedFactor k (z₂ : ℂ) := by
        intro k; simp [slepianEigenfn_apply, complex_besselJ_eq_pow_mul_reduced]; ring
      rw [hfac 3, hfac 2] at hcross
      have hnz : (z₂ : ℂ) ^ (1 / 2 : ℂ) * (z₂ : ℂ) ^ 3 ≠ 0 :=
        mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hz₂C)) (pow_ne_zero 3 hz₂C)
      exact mul_left_cancel₀ hnz (by linear_combination hcross)
    have hL : Tendsto (fun z₂ : ℝ ↦ ((z₁ : ℂ) * slepianEigenfn 2 1 z₁ / 8) *
        besselJReducedFactor 3 (z₂ : ℂ)) (𝓝[>] 0)
        (𝓝 (((z₁ : ℂ) * slepianEigenfn 2 1 z₁ / 8) * besselJReducedFactor 3 0)) :=
      (continuous_const.mul
        (contDiff_besselJReducedFactor_real 3).continuous).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hR : Tendsto (fun z₂ : ℝ ↦ (slepianEigenfn 3 1 z₁ / 4) *
        besselJReducedFactor 2 (z₂ : ℂ)) (𝓝[>] 0)
        (𝓝 ((slepianEigenfn 3 1 z₁ / 4) * besselJReducedFactor 2 0)) :=
      (continuous_const.mul
        (contDiff_besselJReducedFactor_real 2).continuous).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim := tendsto_nhds_unique_of_eventuallyEq hL hR
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hz₁) hpt)
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℂ)⁻¹ = 1 / 6 := by norm_num
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ = 1 / 2 := by norm_num
    rw [besselJReducedFactor_zero 3, besselJReducedFactor_zero 2, hfac3, hfac2] at hlim
    linear_combination -48 * hlim
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_besselEigenfn_pos 2
  have hev : (fun z ↦ 6 * slepianEigenfn 3 1 z) =ᶠ[𝓝 δ] fun z ↦ (z : ℂ) * slepianEigenfn 2 1 z :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hδ) hrel
  have hdL := ((hasDerivAt_slepianEigenfn_z_sub (by omega : 1 ≤ 3) zero_le_one hδ.ne').const_mul
    (6 : ℂ)).deriv
  have hdR := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_id' δ)).mul
    (hasDerivAt_slepianEigenfn_z 2 zero_le_one hδ.ne')).deriv
  have hder_eq := hdL.symm.trans (hev.deriv_eq.trans hdR)
  have hrelδ := hrel δ hδ
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
    Nat.cast_ofNat, Nat.reduceSub] at hder_eq
  have h0 : 2 * (δ : ℂ) ^ 3 * slepianEigenfn 2 1 δ = 0 := by
    field_simp [hδC] at hder_eq
    linear_combination 6 * hder_eq + (30 - 2 * (δ : ℂ) ^ 2) * hrelδ
  have hne : slepianEigenfn 2 1 δ ≠ 0 := by
    rw [slepianEigenfn_eq_besselEigenfn 2 zero_le_one hδ.le]
    exact Complex.ofReal_ne_zero.mpr (hpos 1 δ zero_lt_one le_rfl hδ le_rfl).ne'
  exact hne ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 3 hδC)))

/-- Case-1 discrepancy disproof: the literal printed sixth-order operator `ex2PrintedNiceDiffOp`
fails to commute with `K₂` at `G = 2, T = 1, t₂ = 1`, both verbatim (`+ 3 G² t₂ 𝔸₁`) and in the
monic parameter `t̃₂ = (4/3) t₂` (`+ 3 G² t̃₂ 𝔸₁`). -/
theorem ex2_printed_nice2_not_comm :
    (¬ ∀ (G T t₂ : ℝ), 0 < G → 0 < T → (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) →
      ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
        ex2PrintedNiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (fun t ↦ K₂ t₂ T t z₂) z₁ =
          ex2PrintedNiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (fun s ↦ K₂ t₂ T z₁ s) z₂) ∧
    (¬ ∀ (G T t₂ : ℝ), 0 < G → 0 < T → (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) →
      let ttilde₂ := (4 / 3 : ℝ) * t₂
      ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
        ex2PrintedMonicNiceDiffOp (G : ℂ) (T : ℂ) (ttilde₂ : ℂ) (fun t ↦ K₂ t₂ T t z₂) z₁ =
          ex2PrintedMonicNiceDiffOp (G : ℂ) (T : ℂ) (ttilde₂ : ℂ) (fun s ↦ K₂ t₂ T z₁ s) z₂) := by
  have hθ : ∀ x ∈ Set.Icc (0 : ℝ) 1, redTheta₃ 1 x ≠ 0 := fun x _ ↦ by
    simp only [redTheta₃_apply]; positivity
  have hcomm := ex2_commutes (by norm_num : (0 : ℝ) < 2) zero_lt_one 1 hθ
  have hK_cd := (K₂_continuous_and_smooth 1 zero_le_one hθ).2
  have hS : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
  have hnice : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex2NiceDiffOp 2 1 1 (fun t ↦ K₂ 1 1 t z₂) z₁ =
        ex2NiceDiffOp 2 1 1 (fun s ↦ K₂ 1 1 z₁ s) z₂ := by
    intro z₁ z₂ hz₁ hz₂
    have hmem : (z₁, z₂) ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) :=
      ⟨Set.mem_compl_singleton_iff.mpr hz₁, Set.mem_compl_singleton_iff.mpr hz₂⟩
    have hK1 : ContDiffAt ℝ ∞ (fun t ↦ K₂ 1 1 t z₂) z₁ :=
      (hK_cd.contDiffAt (hS.mem_nhds hmem)).comp z₁ (contDiffAt_id.prodMk contDiffAt_const)
    have hK2 : ContDiffAt ℝ ∞ (fun s ↦ K₂ 1 1 z₁ s) z₂ :=
      (hK_cd.contDiffAt (hS.mem_nhds hmem)).comp z₂ (contDiffAt_const.prodMk contDiffAt_id)
    have heq := hcomm.1 z₁ z₂ hz₁ hz₂
    rw [hcomm.2.1 _ z₁ hz₁ hK1, hcomm.2.1 _ z₂ hz₂ hK2] at heq; exact heq
  refine ⟨fun h ↦ ex2_a1_not_comm_K2 fun z₁ z₂ hz₁ hz₂ ↦ ?_,
    fun h ↦ ex2_a1_not_comm_K2 fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · have hp := h 2 1 1 (by norm_num) zero_lt_one hθ z₁ z₂ hz₁ hz₂
    have hdiff := congrArg₂ (· - ·) (hnice z₁ z₂ hz₁ hz₂) hp
    simp only [ex2NiceDiffOp_apply, ex2PrintedNiceDiffOp_apply, Complex.ofReal_ofNat,
      Complex.ofReal_one] at hdiff
    have h52 : (52 : ℂ) * slepianDiffOp 2 1 1 (fun t ↦ K₂ 1 1 t z₂) z₁ =
        (52 : ℂ) * slepianDiffOp 2 1 1 (fun s ↦ K₂ 1 1 z₁ s) z₂ := by linear_combination hdiff
    exact mul_left_cancel₀ (by norm_num) h52
  · have hp := h 2 1 1 (by norm_num) zero_lt_one hθ z₁ z₂ hz₁ hz₂
    have hdiff := congrArg₂ (· - ·) (hnice z₁ z₂ hz₁ hz₂) hp
    simp only [ex2NiceDiffOp_apply, ex2PrintedMonicNiceDiffOp_apply, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] at hdiff
    have h48 : (48 : ℂ) * slepianDiffOp 2 1 1 (fun t ↦ K₂ 1 1 t z₂) z₁ =
        (48 : ℂ) * slepianDiffOp 2 1 1 (fun s ↦ K₂ 1 1 z₁ s) z₂ := by linear_combination hdiff
    exact mul_left_cancel₀ (by norm_num) h48

end Papers.arxiv_2107_00688
